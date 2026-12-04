import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket

def Table1955048825.witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[
  ⟨.or, [8, 11]⟩,
  ⟨.and, [3, 11]⟩,
  ⟨.or, [2, 13]⟩,
  ⟨.or, [12, 10]⟩,
  ⟨.or, [0, 6]⟩,
  ⟨.or, [1, 4]⟩,
  ⟨.or, [2, 7]⟩,
  ⟨.or, [16, 14]⟩,
  ⟨.and, [16, 18]⟩,
  ⟨.and, [17, 15]⟩,
  ⟨.or, [4, 20]⟩,
  ⟨.or, [8, 22]⟩,
  ⟨.not, [23]⟩,
  ⟨.and, [19, 24]⟩,
  ⟨.or, [21, 25]⟩], 26⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem Table1955048825.one_not_upper :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧ PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 15 ∧
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 1955048825 (6*i.val+j.val)) C := by
  refine ⟨Table1955048825.witness, ?_, ?_, by decide, by decide, by decide⟩
  · intro g hg
    simp only [Table1955048825.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro j hj
    change j < 15 at hj
    have hh : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

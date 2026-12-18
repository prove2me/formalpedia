-- Prove2me | Theorems.hex_d8.hex_30.Thm_DaycareSiblings_completion_example
-- name    : DaycareSiblings.completion_example
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:49:21.168872+00:00
-- url     : https://prove2.me/theorems/d8304875-6c05-5486-a74b-d9ecf9622ce9
-- title:
--   Appendix A — the completion of identical lists (A, B) for two new-applicant siblings
-- statement:
--   Two new-applicant siblings, the older first, submit identical lists $L_1=L_2=(A,B)$ with $A\ne B$. The completion rule (5) produces exactly the following orderings, where omitted tuples violate the rule and are unacceptable:
--   - joint/full: $(A,A)\succ(B,B)\succ(\emptyset,\emptyset)$;
--   - joint/partial: $(A,A)\succ(B,B)\succ(A,\emptyset)\succ(\emptyset,A)\succ(B,\emptyset)\succ(\emptyset,B)\succ(\emptyset,\emptyset)$;
--   - split/full: $(A,A)\succ(B,B)\succ(A,B)\succ(B,A)\succ(\emptyset,\emptyset)$;
--   - split/partial: $(A,A)\succ(B,B)\succ(A,B)\succ(B,A)\succ(A,\emptyset)\succ(\emptyset,A)\succ(B,\emptyset)\succ(\emptyset,B)\succ(\emptyset,\emptyset)$.
--
--   Differences from the source:
--   - encoding: tuples (x, y) with ∅ for no placement, facilities A, B → maps Fin 2 → Option D written ![x, y] with none for ∅, for any type D with decidable equality and A ≠ B; orderings as lists, most preferred first; reason: same orderings; the facility type plays no role beyond A ≠ B
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Completion example (Appendix A), p. 38

import Mathlib
import Definitions.hex_a5.hex_14.Def_DaycareSiblings_Reports
import Definitions.hex_04.hex_f7.Def_DaycareSiblings_Completion

/-!
# Completion example (Appendix A)

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, Completion example (Appendix A), p. 38 (PDF 39):
"For illustration, suppose two new-applicant siblings submit identical lists `L_1 = L_2 = (A, B)`.
The induced ordering is
joint/full: `(A, A) ≻ (B, B) ≻ (∅, ∅)`,
joint/partial: `(A, A) ≻ (B, B) ≻ (A, ∅) ≻ (∅, A) ≻ (B, ∅) ≻ (∅, B) ≻ (∅, ∅)`,
split/full: `(A, A) ≻ (B, B) ≻ (A, B) ≻ (B, A) ≻ (∅, ∅)`,
split/partial: `(A, A) ≻ (B, B) ≻ (A, B) ≻ (B, A) ≻ (A, ∅) ≻ (∅, A) ≻ (B, ∅) ≻ (∅, B) ≻ (∅, ∅)`.
Tuples omitted from a line violate that processing rule and are treated as unacceptable."
-/

namespace DaycareSiblings

/-- **Completion example** (Appendix A, p. 38). For two new-applicant siblings (older child first)
with identical ROLs `L_1 = L_2 = (A, B)`, `A ≠ B`, the completion rule (5) produces exactly the four
printed orderings (most preferred first; `none` is `∅`; the last entry is the outside option). -/
theorem completion_example {D : Type*} [DecidableEq D] (A B : D) (hAB : A ≠ B) :
    completion (JointSplit.joint, FullPartial.full) (fun _ : Fin 2 => [A, B]) =
      [![some A, some A], ![some B, some B], ![none, none]] ∧
    completion (JointSplit.joint, FullPartial.«partial») (fun _ : Fin 2 => [A, B]) =
      [![some A, some A], ![some B, some B], ![some A, none], ![none, some A],
        ![some B, none], ![none, some B], ![none, none]] ∧
    completion (JointSplit.split, FullPartial.full) (fun _ : Fin 2 => [A, B]) =
      [![some A, some A], ![some B, some B], ![some A, some B], ![some B, some A], ![none, none]] ∧
    completion (JointSplit.split, FullPartial.«partial») (fun _ : Fin 2 => [A, B]) =
      [![some A, some A], ![some B, some B], ![some A, some B], ![some B, some A],
        ![some A, none], ![none, some A], ![some B, none], ![none, some B], ![none, none]] := by sorry

end DaycareSiblings

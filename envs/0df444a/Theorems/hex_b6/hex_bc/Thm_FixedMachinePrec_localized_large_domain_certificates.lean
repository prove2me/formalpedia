-- Prove2me | Theorems.hex_b6.hex_bc.Thm_FixedMachinePrec_localized_large_domain_certificates
-- name    : FixedMachinePrec.localized_large_domain_certificates
-- status  : Open
-- author  : @kj
-- created : 2026-11-27T07:35:30.416496+00:00
-- url     : https://prove2.me/theorems/b6bc6882-2024-5149-b83f-b11986b5a700
-- title:
--   Localization data for large domains and their marks
-- statement:
--   Construct a collection of marked feasible domains with the localization data of §7. Each nonroot domain is the union of its high part, given by an exact qualifier intersected with a boundary predicate and excluding a weak boundary predicate, and its low part. On the same side the low part is the intersection of two boundary predicates excluding a third and a flat carry; on the opposite side it has a six-leaf description. The exact qualifier and flat carry budgets are $3m$ and $m$. At each mark the input-time prefix is selected on the node either by one boundary predicate union a cutoff minus a boundary predicate (cutoff budget $m+1$), or by a five-leaf formula. Large gaps remain in the collection; single-slot gaps are antichains. Boundary predicates may include complemented atoms, so these descriptions allow either working frame.
-- source:
--   Auxiliary result for K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, 1 November 2026, §7, Proposition on the annotated hierarchy and lemmas “Exact global localization of a child” and “A linear formula budget”; https://arxiv.org/abs/2611.09392v1.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy

namespace FixedMachinePrec

theorem localized_large_domain_certificates {N : ℕ} (m : ℕ) (prec : Fin N → Fin N → Prop) [DecidableRel prec] (hm : 3 ≤ m) (hp : IsStrictOrder' prec) (rank : Fin N → ℕ) (hr : IsTopoRank prec rank)
    (hf : ∃ S, IsFullSchedule prec m Finset.univ S) :
let F := family prec rank m
    let atom := F 1
    ∃ D : Finset (Finset (Fin N)), (m < N → Finset.univ ∈ D) ∧
      (∀ V ∈ D, V = Finset.univ ∨ ∃ Q ∈ F (3*m), ∃ P ∈ atom, ∃ B ∈ atom, ∃ L,
        V = ((Q ∩ P) \ B) ∪ L ∧
        ((∃ X ∈ atom, ∃ Y ∈ atom, ∃ Z ∈ atom, ∃ H ∈ F m, L = (X ∩ Y) \ (Z ∪ H)) ∨ L ∈ F 6)) ∧
      ∀ W ∈ D, m < W.card → ∃ S marks, IsFullSchedule prec m W S ∧ marks ≠ [] ∧
        marks.Pairwise (· < ·) ∧ (∀ t ∈ marks, 1 ≤ t ∧ t ≤ S.length) ∧
        (∀ t ∈ marks, (∃ P ∈ atom, ∃ H ∈ F (m+1), ∃ B ∈ atom,
          slotsBetween S 0 t = W ∩ (P ∪ (H \ B))) ∨
          ∃ X ∈ F 5, slotsBetween S 0 t = W ∩ X) ∧
        ∀ A ∈ gaps S marks, A.Nonempty → (A ∈ D ∧ m < A.card ∧ A.card < W.card) ∨
          (A.card = m ∧ IsAntichainSet prec A) := by sorry

end FixedMachinePrec

-- Prove2me | Theorems.hex_82.hex_12.Thm_FixedMachinePrec_common_cutoff_spare_endpoint
-- name    : FixedMachinePrec.common_cutoff_spare_endpoint
-- status  : Proved
-- author  : @kj
-- created : 2026-11-27T11:20:24.799233+00:00
-- url     : https://prove2.me/theorems/82120a14-4d75-4faf-9f25-743a7690ff50
-- title:
--   Common-cutoff promotion with an unchargeable endpoint job
-- statement:
--   A promotion starts at an actual separator or at the exterior position zero. The exterior descendant predicate is upward closed on the domain and covers the starting cutoff when the separator is exterior. The new position separates both consecutive cutoffs. If it advances, its slot contains a job with no predecessor among the old high jobs. Position zero retains its exterior interpretation and is never counted as a slot.
-- source:
--   Auxiliary result for K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, 1 November 2026, arXiv:2611.09392v1, common-cutoff walk and “A spare endpoint and at most $m$ entries”.

import Mathlib
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem common_cutoff_spare_endpoint {N : ℕ} (m : ℕ) (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (U : Finset (Fin N))
    (pri : List (Fin N)) (hl : IsPriorityList p U pri) (S : List (Finset (Fin N))) (norm : IsNormalized p m U pri S)
    (k s : ℕ) (hk : k < U.card) (ext : Finset (Fin N))
    (up : ∀ x ∈ ext, ∀ y ∈ U, p x y → y ∈ ext) :
    let sep := fun L r => if r = 0 then L ⊆ ext else Separates p S L r
    sep (priorityPrefix pri k) s → ∃ t ≥ s, sep (priorityPrefix pri k) t ∧ sep (priorityPrefix pri (k+1)) t ∧
      (s < t → ∃ e ∈ S.getD (t-1) ∅, ∀ y ∈ U \ priorityPrefix pri k, ¬p y e) := by sorry

end FixedMachinePrec

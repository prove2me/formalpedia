-- Prove2me | Theorems.hex_6c.hex_1f.Thm_FixedMachinePrec_common_cutoff_actual_walk
-- name    : FixedMachinePrec.common_cutoff_actual_walk
-- status  : Proved
-- author  : @kj
-- created : 2026-11-27T09:54:56.883047+00:00
-- url     : https://prove2.me/theorems/6c1fd09d-26fa-420b-be3b-20c97196e708
-- title:
--   Common-cutoff walk starting at an actual slot
-- statement:
--   Starting with an actual separator for a priority prefix in a normalized full schedule, promote its next job. There is an actual slot at or after the starting slot separating both the old and the new prefix in the same schedule.
-- source:
--   Auxiliary result for K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, 1 November 2026, arXiv:2611.09392v1, §7, lemma “Common-cutoff walk”, actual starting slot (no exterior boundary).

import Mathlib
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator

namespace FixedMachinePrec

theorem common_cutoff_actual_walk {N : ℕ} (m : ℕ) (p : Fin N → Fin N → Prop) [DecidableRel p] (hp : IsStrictOrder' p) (U : Finset (Fin N))
    (pri : List (Fin N)) (hl : IsPriorityList p U pri) (S : List (Finset (Fin N))) (norm : IsNormalized p m U pri S)
    (k s : ℕ) (hk : k < U.card) (hs : Separates p S (priorityPrefix pri k) s) :
    ∃ t ≥ s, Separates p S (priorityPrefix pri k) t ∧ Separates p S (priorityPrefix pri (k+1)) t := by sorry

end FixedMachinePrec

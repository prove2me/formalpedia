-- Prove2me | Theorems.hex_68.hex_b6.Thm_FixedMachinePrec_all_slots_short_hierarchy
-- name    : FixedMachinePrec.all_slots_short_hierarchy
-- status  : Proved
-- author  : @kj
-- created : 2026-11-27T11:24:53.021061+00:00
-- url     : https://prove2.me/theorems/68b6d08e-0f30-4d70-b2cc-c5cbde774d7b
-- title:
--   A one-node hierarchy for at most $2m+7$ slots
-- statement:
--   Any full feasible schedule on the whole ground set with at most $2m+7$ slots has a hierarchy within the exact node and cut budgets of Theorem 5.8. This special case does not require the general annotated-hierarchy construction.
-- source:
--   Auxiliary result for K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, 1 November 2026, independent special case of Theorem 5.8 and Definition 5.7, pp. 15–17; https://arxiv.org/abs/2611.09392v1.

import Mathlib
import Definitions.hex_68.hex_1a.Def_FixedMachinePrec_Formula
import Definitions.hex_61.hex_1e.Def_FixedMachinePrec_Hierarchy

namespace FixedMachinePrec

theorem all_slots_short_hierarchy {N : ℕ} (m : ℕ) (p : Fin N → Fin N → Prop) [DecidableRel p] (rank : Fin N → ℕ)
    (S : List (Finset (Fin N))) (hs : IsFullSchedule p m Finset.univ S) (short : S.length ≤ 2*m+7) :
    Described p m (family p rank m (4*m+5)) (family p rank m (m+3)) Finset.univ := by sorry

end FixedMachinePrec

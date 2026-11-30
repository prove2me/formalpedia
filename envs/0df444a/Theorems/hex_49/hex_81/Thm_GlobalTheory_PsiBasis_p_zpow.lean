-- Prove2me | Theorems.hex_49.hex_81.Thm_GlobalTheory_PsiBasis_p_zpow
-- name    : GlobalTheory.PsiBasis.p_zpow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:03:21.354096+00:00
-- url     : https://prove2.me/theorems/4981d307-a944-40a2-9311-3bda47e21371
-- title:
--   Psi Basis: p zpow
-- statement:
--   The Psi Basis construction uses the p zpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompOneAddPowMul.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompOneAddPowMul.lean#L29-L35

import Mathlib
import Definitions.hex_7e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompOneAddPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.PsiBasis
variable {k : Type} [Field k]

theorem GlobalTheory.PsiBasis.p_zpow (s : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : k) : k⸨X⸩) ^ s = HahnSeries.single s 1 := by sorry

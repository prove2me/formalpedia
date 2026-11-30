-- Prove2me | Theorems.hex_7a.hex_8d.Thm_GlobalTheory_CompleteBaseChange_isHausdorff_pi
-- name    : GlobalTheory.CompleteBaseChange.isHausdorff_pi
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T15:15:43.481181+00:00
-- url     : https://prove2.me/theorems/7a8df498-a4f4-45cd-bf2f-8bf22e75dd99
-- title:
--   Complete Base Change: is Hausdorff pi
-- statement:
--   The Complete Base Change construction uses the is Hausdorff pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ExistsPolynomialSubMem.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/ExistsPolynomialSubMem.lean#L42-L45

import Mathlib
import Definitions.hex_dc.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsPolynomialSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries IsLocalRing
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompleteBaseChange

theorem GlobalTheory.CompleteBaseChange.isHausdorff_pi {R M : Type*} (ι : Type*) [CommRing R] [AddCommGroup M] [Module R M]
    {J : Ideal R} (hJ : J.FG) [IsHausdorff J M] : IsHausdorff J (ι → M) := by sorry

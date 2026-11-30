-- Prove2me | Theorems.hex_63.hex_76.Thm_GlobalTheory_PhiGam_Model_coeff_decomp
-- name    : GlobalTheory.PhiGam.Model.coeff_decomp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:49:44.51194+00:00
-- url     : https://prove2.me/theorems/6376b2d9-18a5-46b5-91bc-d2f025e9eca9
-- title:
--   Model: coeff decomp
-- statement:
--   The Model construction uses the coeff decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L185-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L185-L187

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_5a.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LatticeMembershipByPowerSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.Model
open scoped LaurentSeries PowerSeries
open GlobalTheory.PhiGam
variable {k : Type} [Field k]

theorem GlobalTheory.PhiGam.Model.coeff_decomp (c : k) (b : k⟦X⟧) : (c • (vv k)⁻¹ + (b : k⸨X⸩)).coeff (-1) = c := by sorry

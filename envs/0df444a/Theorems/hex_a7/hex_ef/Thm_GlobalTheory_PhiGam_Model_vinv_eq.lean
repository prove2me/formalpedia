-- Prove2me | Theorems.hex_a7.hex_ef.Thm_GlobalTheory_PhiGam_Model_vinv_eq
-- name    : GlobalTheory.PhiGam.Model.vinv_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:51:15.979615+00:00
-- url     : https://prove2.me/theorems/a7ef825e-39f1-5a33-9206-779610c5ebcf
-- title:
--   Model: vinv eq
-- statement:
--   The Model construction uses the vinv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L180-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L180-L183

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

theorem GlobalTheory.PhiGam.Model.vinv_eq : (vv k)⁻¹ = HahnSeries.single (-1) 1 := by sorry

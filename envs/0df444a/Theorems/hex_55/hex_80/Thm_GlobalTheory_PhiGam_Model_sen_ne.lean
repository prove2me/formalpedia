-- Prove2me | Theorems.hex_55.hex_80.Thm_GlobalTheory_PhiGam_Model_sen_ne
-- name    : GlobalTheory.PhiGam.Model.sen_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:52:05.673346+00:00
-- url     : https://prove2.me/theorems/5580e68d-f891-4bcc-ac30-ea30987f2831
-- title:
--   Model: sen ne
-- statement:
--   The Model construction uses the sen ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L262-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L262-L300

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

theorem GlobalTheory.PhiGam.Model.sen_ne {x : k} (hx : x ≠ 1) : sen (lin (gA k)) (lat k (-1)) x = 0 := by sorry

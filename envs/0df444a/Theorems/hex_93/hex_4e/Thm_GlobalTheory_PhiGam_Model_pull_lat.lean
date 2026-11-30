-- Prove2me | Theorems.hex_93.hex_4e.Thm_GlobalTheory_PhiGam_Model_pull_lat
-- name    : GlobalTheory.PhiGam.Model.pull_lat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:50:39.43927+00:00
-- url     : https://prove2.me/theorems/934e0a3d-9751-4656-8f99-6ec0757963f3
-- title:
--   Model: pull lat
-- statement:
--   The Model construction uses the pull lat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L307-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L307-L324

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

theorem GlobalTheory.PhiGam.Model.pull_lat (p : ℕ) [Fact p.Prime] (a : ℤ) :
    pull (lin (ringModel p).φ) (lat (ZMod p) a) = lat (ZMod p) (p * a) := by sorry

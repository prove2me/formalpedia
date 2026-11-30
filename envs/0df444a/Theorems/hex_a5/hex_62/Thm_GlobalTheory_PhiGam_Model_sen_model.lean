-- Prove2me | Theorems.hex_a5.hex_62.Thm_GlobalTheory_PhiGam_Model_sen_model
-- name    : GlobalTheory.PhiGam.Model.sen_model
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:07:17.659371+00:00
-- url     : https://prove2.me/theorems/a5622bce-8cad-464e-b539-7feb1df64a92
-- title:
--   Model: sen model
-- statement:
--   The Model construction uses the sen model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L344-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L344-L349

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

theorem GlobalTheory.PhiGam.Model.sen_model (p : ℕ) [Fact p.Prime] (n : ℕ) (i : ZMod n) (x : ZMod p) :
    sen ((modModel p n).γ i) (lat (ZMod p) (-1)) x = if x = 1 then 1 else 0 := by sorry

-- Prove2me | Theorems.hex_c7.hex_4a.Thm_GlobalTheory_PhiGam_Model_condAB
-- name    : GlobalTheory.PhiGam.Model.condAB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:20:05.909802+00:00
-- url     : https://prove2.me/theorems/c74afd6f-b800-5163-bfa1-d76519d20741
-- title:
--   Model: cond AB
-- statement:
--   The Model construction uses the cond AB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L326-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LatticeMembershipByPowerSeries.lean#L326-L339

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

theorem GlobalTheory.PhiGam.Model.condAB (p : ℕ) [Fact p.Prime] (n : ℕ) (a : ℤ) :
    CondAB (modModel p n).φ (fun _ => (1 - p) * a) (fun _ => (p - 1) * a) (fun _ => lat (ZMod p) a) := by sorry

-- Prove2me | Theorems.hex_74.hex_14.Thm_GlobalTheory_KummerEisensteinGalois_Smoothing_not_dvd_val_iff_isUnit
-- name    : GlobalTheory.KummerEisensteinGalois.Smoothing.not_dvd_val_iff_isUnit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:45.060986+00:00
-- url     : https://prove2.me/theorems/7414a931-4099-4368-8f4f-81cba79fcba8
-- title:
--   Smoothing: not dvd val iff is Unit
-- statement:
--   The Smoothing construction uses the not dvd val iff is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PieceUnitSetEqSmoothingMulPieceRaw.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PieceUnitSetEqSmoothingMulPieceRaw.lean#L56-L60

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceUnitSetEqSmoothingMulPieceRaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.Smoothing
variable {K : Type*} [Field K] [CharZero K]

theorem GlobalTheory.KummerEisensteinGalois.Smoothing.not_dvd_val_iff_isUnit {p n : ℕ} [hp : Fact p.Prime] (hn : 0 < n) (y : ZMod (p ^ n)) :
    ¬ p ∣ y.val ↔ IsUnit y := by sorry

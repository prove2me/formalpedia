-- Prove2me | Theorems.hex_71.hex_f9.Thm_GlobalTheory_KummerEisensteinGalois_Smoothing_isUnit_intCast_of_not_dvd
-- name    : GlobalTheory.KummerEisensteinGalois.Smoothing.isUnit_intCast_of_not_dvd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:01:16.239734+00:00
-- url     : https://prove2.me/theorems/71f96c6a-9be5-4184-89f2-ec6964f879cb
-- title:
--   Smoothing: is Unit int Cast of not dvd
-- statement:
--   The Smoothing construction uses the is Unit int Cast of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PieceUnitSetEqSmoothingMulPieceRaw.lean#L62-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PieceUnitSetEqSmoothingMulPieceRaw.lean#L62-L72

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

theorem GlobalTheory.KummerEisensteinGalois.Smoothing.isUnit_intCast_of_not_dvd {p n : ℕ} [hp : Fact p.Prime] {c : ℤ}
    (hc : ¬ (p : ℤ) ∣ c) : IsUnit (c : ZMod (p ^ n)) := by sorry

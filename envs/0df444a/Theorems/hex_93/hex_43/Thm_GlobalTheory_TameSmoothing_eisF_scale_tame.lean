-- Prove2me | Theorems.hex_93.hex_43.Thm_GlobalTheory_TameSmoothing_eisF_scale_tame
-- name    : GlobalTheory.TameSmoothing.eisF_scale_tame
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:44.965716+00:00
-- url     : https://prove2.me/theorems/934310b7-f866-402c-b5a4-b7c982e52289
-- title:
--   Tame Smoothing: eis F scale tame
-- statement:
--   The Tame Smoothing construction uses the eis F scale tame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PieceTUnitSetEqFourPieceTRaw.lean#L24-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PieceTUnitSetEqFourPieceTRaw.lean#L24-L35

import Mathlib
import Definitions.hex_25.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PieceEqPieceT
import Definitions.hex_c8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceUnitSetEqSmoothingMulPieceRaw
import Definitions.hex_36.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceTUnitSetEqFourPieceTRaw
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
open GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.Smoothing
open GlobalTheory GlobalTheory.TameSmoothing
variable {K : Type*} [Field K] [CharZero K]

theorem GlobalTheory.TameSmoothing.eisF_scale_tame {j N p n : ℕ} [NeZero p] (hN : 0 < N) {ζ : K} (hζ : ζ ^ (N * p ^ n) = 1) (e : ℤ)
    (γ δ : GL (Fin 2) (ZMod (p ^ n))) (i : Fin 2) (w : ℤ × ℤ)
    (h : ∀ l, (δ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) i l =
      (e : ZMod (p ^ n)) * (γ : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) i l) :
    eisF j (N * p ^ n) ζ (e * (rowT N p n γ i w).1) (e * (rowT N p n γ i w).2) =
      eisF j (N * p ^ n) ζ (rowT N p n δ i (e * w.1, e * w.2)).1 (rowT N p n δ i (e * w.1, e * w.2)).2 := by sorry

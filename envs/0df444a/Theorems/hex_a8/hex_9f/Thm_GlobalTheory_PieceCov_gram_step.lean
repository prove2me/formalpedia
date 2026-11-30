-- Prove2me | Theorems.hex_a8.hex_9f.Thm_GlobalTheory_PieceCov_gram_step
-- name    : GlobalTheory.PieceCov.gram_step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:16:56.633524+00:00
-- url     : https://prove2.me/theorems/a89ff979-ee12-52e3-aec2-7a361eb08fd1
-- title:
--   Piece Cov: gram step
-- statement:
--   The Piece Cov construction uses the gram step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HeightFlagPieceTriangularFrame.lean#L243-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HeightFlagPieceTriangularFrame.lean#L243-L276

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_84.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDual
import Definitions.hex_0f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsNeZeroForallNormLeOfCovolumeLe
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_1b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HeightFlagPieceTriangularFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.PieceCov
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.PieceCov.gram_step {n m j : ℕ} (φ : E →+* ℂ) (P : Matrix (Fin n) (Fin n) ℂ)
    (F : ℕ → Submodule (𝓞 E) (Fin n → E)) {r : ℕ → ℕ} (U : ∀ b, Matrix (Fin n) (Fin (r b)) ℂ)
    (hU : Biorth r m U (fun b => (U b)ᴴ)) (hF : ∀ k y, y ∈ locFlag φ P F k ↔ ∀ b, k ≤ b → (U b)ᴴ *ᵥ y = 0)
    (b : ℕ) (e : Fin j → Fin n → E) (he : ∀ a, e a ∈ F b)
    (hsp : Submodule.span E (Set.range e) = Submodule.span E (F b : Set (Fin n → E)))
    (t : Fin (r b) → Fin n → E) (ht : ∀ a, t a ∈ F (b + 1)) :
    ((cm φ P (Sum.elim e t))ᴴ * cm φ P (Sum.elim e t)).det.re =
      ((cm φ P e)ᴴ * cm φ P e).det.re * ‖((U b)ᴴ * cm φ P t).det‖ ^ 2 := by sorry

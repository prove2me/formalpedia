-- Prove2me | Theorems.hex_c5.hex_52.Thm_GlobalTheory_PieceCov_relIndex_split
-- name    : GlobalTheory.PieceCov.relIndex_split
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:16:28.472532+00:00
-- url     : https://prove2.me/theorems/c5522385-d93a-5452-bc9f-2c7be1037ac3
-- title:
--   Piece Cov: rel Index split
-- statement:
--   The Piece Cov construction uses the rel Index split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HeightFlagPieceTriangularFrame.lean#L35-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HeightFlagPieceTriangularFrame.lean#L35-L75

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

theorem GlobalTheory.PieceCov.relIndex_split {R V W : Type} [CommRing R] [AddCommGroup V] [AddCommGroup W] [Module R V] [Module R W]
    (p : V →ₗ[R] W) (s : W →ₗ[R] V) (hps : ∀ w, p (s w) = w) {F₀ F₁ S₀ : Submodule R V} {Λ S : Submodule R W}
    (h01 : F₀ ≤ F₁) (h0 : ∀ y ∈ F₀, p y = 0) (h1 : ∀ y ∈ F₁, p y ∈ Λ ∧ y - s (p y) ∈ F₀)
    (hs : ∀ w ∈ Λ, s w ∈ F₁) (hS₀ : S₀ ≤ F₀) (hS : S ≤ Λ) :
    (S₀ ⊔ S.map s).toAddSubgroup.relIndex F₁.toAddSubgroup =
      S₀.toAddSubgroup.relIndex F₀.toAddSubgroup * S.toAddSubgroup.relIndex Λ.toAddSubgroup := by sorry

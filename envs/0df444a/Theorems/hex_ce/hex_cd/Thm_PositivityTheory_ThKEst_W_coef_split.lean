-- Prove2me | Theorems.hex_ce.hex_cd.Thm_PositivityTheory_ThKEst_W_coef_split
-- name    : PositivityTheory.ThKEst.W.coef_split
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T23:23:23.492506+00:00
-- url     : https://prove2.me/theorems/cecd344e-c0a5-5e19-8fc5-34aea1c2a00b
-- title:
--   W: coef split
-- statement:
--   The W construction uses the coef split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/CoefBd.lean#L131-L188
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/CoefBd.lean#L131-L188

import Mathlib
import Definitions.hex_e7.hex_a9.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ContinuousMixedSymm
import Definitions.hex_0c.hex_2a.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FinBound
import Definitions.hex_d9.hex_71.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatCpt
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_1b.hex_a6.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefBd
import Theorems.hex_49.hex_97.Thm_GlobalTheory_EmbChart_atPlace_mul_right
import Theorems.hex_fc.hex_50.Thm_GlobalTheory_EmbChart_evFin_atPlace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK NumberField.mixedEmbedding
open GlobalTheory.EmbChart (atPlace atPlace_mul_right evFin_atPlace)
open scoped TensorProduct ENNReal NNReal Classical
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open PositivityTheory.ThKEst.W
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]

theorem PositivityTheory.ThKEst.W.coef_split [IsTotallyReal F] (hR : CoefReal) {ψ : AddChar (AF F) ℂ} (hstd : IsStd ψ) (μ : Measure (κ → AF F))
    (hμ : μ.IsAddHaarMeasure) {φ₁ φ₂ : (κ → Af F) → ℂ} (h₁ : φ₁ ∈ SB _) (h₂ : φ₂ ∈ SB _) (N : ℕ) :
    ∃ (p : Seminorm ℂ (SInf F κ)) (C : ℝ) (K : Set ((κ → Af F) × (κ → Af F))), Continuous p ∧ 0 ≤ C ∧ IsCompact K ∧
      ∀ (f₁ f₂ : SInf F κ) x y, ‖coef F ψ μ (pureA F f₁ φ₁) (pureA F f₂ φ₂) (spl F κ x, spl F κ y)‖ *
        (1 + ‖x.1‖ + ‖y.1‖) ^ N ≤ C * (p f₁ * p f₂) ∧
        (coef F ψ μ (pureA F f₁ φ₁) (pureA F f₂ φ₂) (spl F κ x, spl F κ y) ≠ 0 → (x.2, y.2) ∈ K) := by sorry

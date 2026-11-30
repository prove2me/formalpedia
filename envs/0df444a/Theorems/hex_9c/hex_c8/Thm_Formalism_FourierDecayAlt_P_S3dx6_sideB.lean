-- Prove2me | Theorems.hex_9c.hex_c8.Thm_Formalism_FourierDecayAlt_P_S3dx6_sideB
-- name    : Formalism.FourierDecayAlt.P.S3dx6.sideB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:26:59.720366+00:00
-- url     : https://prove2.me/theorems/9cc86e94-0a3d-5bf4-86a0-716cd5864700
-- title:
--   S3dx6: side B
-- statement:
--   The S3dx6 construction uses the side B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralAdjoint.lean#L145-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IntegralAdjoint.lean#L145-L164

import Definitions.hex_2c.hex_ee.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointOfIso
import Definitions.hex_fc.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegralAdjoint
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.S3dx6
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Formalism.FourierDecayAlt.P.S3dx6.sideB {Wq : Type} [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [CompleteSpace Wq]
    {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (c : ℂ) {π : Mx k r → (Wq →L[ℂ] Wq)}
    (hrep : IsCRepOn (UWset k r z) π) (hun : ∀ h ∈ UWset k r z, ∀ v, ‖π h v‖ = ‖v‖)
    {σ : Mx k r → (H →L[ℂ] H)} (hU : PI.WBL.Cv.SigU σ) {μW μN : Measure (Mt k r)}
    (hW : B.IsHaarOn (UWset k r z) μW) (hN : B.IsHaarOn (Nset k r) μN) (w0 y : H) {t γ : Mx k r}
    (ht : t ∈ UH (Hpk k r)) (hγ : γ ∈ UH (Hpk k r))
    (hI : Integrable (beInt z c π σ (σ (γ⁻¹ * t) w0) y) (μW.prod μN))
    (hadj : ContinuousLinearMap.adjoint (be z c π σ μW μN (σ (γ⁻¹ * t) w0) y) =
      be z c π σ μW μN y (σ (γ⁻¹ * t) w0)) :
    Integrable (bInt z c π σ w0 y t γ) (μW.prod μN) ∧
      ∫ p, bInt z c π σ w0 y t γ p ∂(μW.prod μN) = be z c π σ μW μN y (σ (γ⁻¹ * t) w0) := by sorry

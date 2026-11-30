-- Prove2me | Theorems.hex_95.hex_7b.Thm_GroundTheory_Automorphic_Reduction_measure_lt_top_of_ringEquiv
-- name    : GroundTheory.Automorphic.Reduction.measure_lt_top_of_ringEquiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:00:57.450639+00:00
-- url     : https://prove2.me/theorems/957bea23-223e-5ebd-8d5e-8c08b7be31cd
-- title:
--   Reduction: measure lt top of ring Equiv
-- statement:
--   The Reduction construction uses the measure lt top of ring Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolume.lean#L49-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionLocalVolume.lean#L49-L123

import Mathlib
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_c1.hex_09.Def_GroundTheory_AutomorphicForms_RestrictedProductMatrix
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
import Definitions.hex_0d.hex_82.Def_GroundTheory_AutomorphicForms_ReductionLocalVolume
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Set Matrix NumberField
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {E 𝕜 : Type*} [NormedField E] [RCLike 𝕜] {m : ℕ}
  [MeasurableSpace (GL (Fin (m + 1)) E)] [BorelSpace (GL (Fin (m + 1)) E)]
  [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]

theorem GroundTheory.Automorphic.Reduction.measure_lt_top_of_ringEquiv (φ : E ≃+* 𝕜) (hφ : ∀ x, ‖φ x‖ = ‖x‖)
    [MeasurableSpace (unitaryGroup (Fin (m + 1)) 𝕜)] [BorelSpace (unitaryGroup (Fin (m + 1)) 𝕜)]
    (hANK : ∀ (ν : Measure (GL (Fin (m + 1)) 𝕜)) [ν.IsHaarMeasure]
      (μK : Measure (unitaryGroup (Fin (m + 1)) 𝕜)) [μK.IsHaarMeasure]
      (μA : Measure (diagPosSubgroup (Fin (m + 1)) 𝕜)) [μA.IsHaarMeasure]
      (μN : Measure (upperUnipotentSubgroup (Fin (m + 1)) 𝕜)) [μN.IsHaarMeasure],
      ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞, Measurable f →
        ∫⁻ g, f g ∂ν = c * ∫⁻ a, ∫⁻ u, ∫⁻ k, f (a * u * Unitary.toUnits k) ∂μK ∂μN ∂μA)
    (μ : Measure (GL (Fin (m + 1)) E)) [μ.IsHaarMeasure]
    (D : PosDiag (Fin (m + 1)) → GL (Fin (m + 1)) E)
    (hD : ∀ r, ((D r : GL (Fin (m + 1)) E) : Matrix (Fin (m + 1)) (Fin (m + 1)) E).map φ =
      diagonal fun i => ((r.1 i : ℝ) : 𝕜))
    {ω : Set (GL (Fin (m + 1)) E)} (hω : IsCompact ω)
    (hωB : ∀ b ∈ ω, (b : Matrix (Fin (m + 1)) (Fin (m + 1)) E).IsUpperTriangular)
    {t c₁ c₂ : ℝ} (ht : 0 < t) (hc₁ : 0 < c₁) :
    μ {g | c₁ ≤ ‖(g : Matrix (Fin (m + 1)) (Fin (m + 1)) E).det‖ ∧
      ‖(g : Matrix (Fin (m + 1)) (Fin (m + 1)) E).det‖ ≤ c₂ ∧
      ∃ b ∈ ω, ∃ r : PosDiag (Fin (m + 1)), (∀ l : Fin m, t * r.1 l.succ ≤ r.1 l.castSucc) ∧
        ∃ k : GL (Fin (m + 1)) E, (∀ y : Fin (m + 1) → E,
          euclidNorm (y ᵥ* (k : Matrix (Fin (m + 1)) (Fin (m + 1)) E)) = euclidNorm y) ∧
          g = b * D r * k} < ⊤ := by sorry

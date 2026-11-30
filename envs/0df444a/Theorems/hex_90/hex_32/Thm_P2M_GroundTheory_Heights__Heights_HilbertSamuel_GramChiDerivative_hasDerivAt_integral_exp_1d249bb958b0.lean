-- Prove2me | Theorems.hex_90.hex_32.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_hasDerivAt_integral_exp_1d249bb958b0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_hasDerivAt_integral_exp_1d249bb958b0
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:22:13.092606+00:00
-- url     : https://prove2.me/theorems/90323523-2550-5289-a90b-2b4793e2e6d5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative has Deriv At integral exp 1d249bb958b0: P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative has Deriv At integ
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative has Deriv At integral exp 1d249bb958b0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative has Deriv At integral exp 1d249bb958b0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramChiDerivative.lean#L39-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramChiDerivative.lean#L39-L84

import Mathlib
import Definitions.hex_f7.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGramChiDerivative
import Definitions.hex_88.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PIntegralOfBergman
import Definitions.hex_5d.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricChange
import Definitions.hex_76.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_HasDerivAtDet
import Definitions.hex_df.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGramChiDerivative
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MeasureTheory Set Filter Topology Metric ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M IntegralOfBergman
open scoped ComplexConjugate InnerProductSpace Matrix ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GramChiDerivative
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_hasDerivAt_integral_exp_1d249bb958b0 [MeasurableSpace X] [OpensMeasurableSpace X] [CompactSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {F : X → ℂ} {u : X → ℝ} (hF : Continuous F)
    (hu : Continuous u) (c t : ℝ) :
    HasDerivAt (fun s ↦ ∫ x, F x * ((Real.exp (c * s * u x) : ℝ) : ℂ) ∂μ)
      (∫ x, F x * ((c * u x * Real.exp (c * t * u x) : ℝ) : ℂ) ∂μ) t := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GramChiDerivative».«hasDerivAt_integral_exp» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_hasDerivAt_integral_exp_1d249bb958b0

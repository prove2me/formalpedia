-- Prove2me | Theorems.hex_b4.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_ptInner_lerp_d7eeeee776ba
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_ptInner_lerp_d7eeeee776ba
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:22:11.462935+00:00
-- url     : https://prove2.me/theorems/b4a3d28b-11df-5ba1-99e8-a05b58fc9660
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative pt Inner lerp d7eeeee776ba: P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative pt Inner lerp d7eeeee776ba
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative pt Inner lerp d7eeeee776ba construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative pt Inner lerp d7eeeee776ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramChiDerivative.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramChiDerivative.lean#L29-L37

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_ptInner_lerp_d7eeeee776ba (W₀ W₁ : Weight L) (n : ℕ) (f g : Fin A.n → X → ℂ) (s : ℝ) (x : X) :
    ptInner (W₀.lerp W₁ s) n f g x =
      ptInner W₀ n f g x * ((Real.exp (-(n : ℝ) * s * Weight.diff W₁ W₀ x) : ℝ) : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GramChiDerivative».«ptInner_lerp» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_ptInner_lerp_d7eeeee776ba

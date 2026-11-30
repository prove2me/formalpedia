-- Prove2me | Theorems.hex_b0.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_trace_eq_08aced5e2cce
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_trace_eq_08aced5e2cce
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:22:12.207135+00:00
-- url     : https://prove2.me/theorems/b01ce9dd-7d14-5cca-aba0-edb78b6323cb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative trace eq 08aced5e2cce: P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative trace eq 08aced5e2cce
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative trace eq 08aced5e2cce construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Gram Chi Derivative trace eq 08aced5e2cce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramChiDerivative.lean#L144-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGramChiDerivative.lean#L144-L231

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
variable [MeasurableSpace X] [BorelSpace X] [CompactSpace X]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_trace_eq_08aced5e2cce (W : Weight L) (dV : SmoothVolume A) {n : ℕ} {V : Submodule ℂ (Fin A.n → X → ℂ)}
    [FiniteDimensional ℂ V] (hV : V ≤ L.sections n)
    (e : Module.Basis (Fin (Module.finrank ℂ V)) ℂ V) (f : X → ℂ) (hf : Continuous f) :
    ((gram W dV n (fun a ↦ (e a : Fin A.n → X → ℂ)))⁻¹ *
        Matrix.of (fun a a' ↦ ∫ x, f x * ptInner W n (e a : Fin A.n → X → ℂ) (e a') x ∂dV.μ)).trace =
      ∫ x, f x * (bergman W dV V n x : ℂ) ∂dV.μ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GramChiDerivative».«trace_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GramChiDerivative_trace_eq_08aced5e2cce

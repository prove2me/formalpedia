-- Prove2me | Theorems.hex_72.hex_8a.Thm_GlobalTheory_T_flow_derivative_integral_by_parts
-- name    : GlobalTheory.T.flow_derivative_integral_by_parts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:21:58.713641+00:00
-- url     : https://prove2.me/theorems/728ac16e-f44a-48cc-a1f5-53f1c5436e59
-- title:
--   T: flow derivative integral by parts
-- statement:
--   The T construction uses the flow derivative integral by parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlowDerivativeIntegralByPartsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlowDerivativeIntegralByPartsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_98.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlowDerivativeIntegralByParts
import Mathlib
import Definitions.hex_97.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlowDerivativeIntegralByPartsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.flow_derivative_integral_by_parts : ∀ {H : Type} [inst : Group H] [inst_1 : TopologicalSpace H] [inst_2 : IsTopologicalGroup H] [inst_3 : LocallyCompactSpace H] [inst_4 : SecondCountableTopology H] [inst_5 : T2Space H] [inst_6 : MeasurableSpace H] [inst_7 : BorelSpace H] (μ : Measure H) [inst_8 : μ.IsHaarMeasure] (𝓕 : Set H) (γ : Multiplicative ℝ →* H), Continuous γ → ∀ (f f₁ : H → ℂ), (∀ x, HasDerivAt (fun t : ℝ => f (x * γ (Multiplicative.ofAdd t))) (f₁ x) 0) → Continuous f₁ → ∀ (t : ℝ), t ≠ 0 → eLpNorm (fun x => (t : ℂ)⁻¹ * (f (x * γ (Multiplicative.ofAdd t)) - f x) - f₁ x) 2 (μ.restrict 𝓕) ≤ ⨆ s ∈ Set.uIcc 0 t, eLpNorm (fun x => f₁ (x * γ (Multiplicative.ofAdd s)) - f₁ x) 2 (μ.restrict 𝓕) := by sorry

-- Prove2me | Theorems.hex_64.hex_78.Thm_GlobalTheory_analyticAt_of_eventually_differentiableAt_fin
-- name    : GlobalTheory.analyticAt_of_eventually_differentiableAt_fin
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:13:30.57805+00:00
-- url     : https://prove2.me/theorems/647862c6-6c5f-598b-8022-183c948f1a3b
-- title:
--   Global Theory: analytic At of eventually differentiable At fin
-- statement:
--   The Global Theory construction uses the analytic At of eventually differentiable At fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondDerivativeHolomorphicSymm.lean#L10-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondDerivativeHolomorphicSymm.lean#L10-L36

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_80.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondDerivativeHolomorphicSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.analyticAt_of_eventually_differentiableAt_fin
    {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
    (φ : E' → E) (b : E') (h : ∀ᶠ c in 𝓝 b, DifferentiableAt ℂ φ c) : AnalyticAt ℂ φ b := by sorry

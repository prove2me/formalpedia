-- Prove2me | Theorems.hex_78.hex_5d.Thm_GlobalTheory_GoodTop_integrableOn_corrC
-- name    : GlobalTheory.GoodTop.integrableOn_corrC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:36:01.002892+00:00
-- url     : https://prove2.me/theorems/785d15cc-1dcc-5a53-8226-f9724fad687c
-- title:
--   Good Top: integrable On corr C
-- statement:
--   The Good Top construction uses the integrable On corr C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnChernTransgressionTermPoincareGrowth.lean#L16-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnChernTransgressionTermPoincareGrowth.lean#L16-L83

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_1c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtTransgressionTopCoeffComplexStatement
import Definitions.hex_42.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransgressionTopCoeffComplexEqZeroOfCutoffZeroStatement
import Definitions.hex_74.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnOffCoordinateHyperplanesOfPoincareBoStatement
import Definitions.hex_1d.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPolarisedTopChernCoeffLeOfWeightedBoundStatement
import Definitions.hex_de.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareCoordinateLengthMemIccAndPosStatement
import Definitions.hex_55.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundFamilyOfIsCompact
import Definitions.hex_21.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnChernTransgressionTermPoincareGrowth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.GoodTop
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Matrix
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.integrableOn_corrC : ∀ {n : ℕ} {r : Type} [Fintype r] [DecidableEq r] (S : Finset (Fin n)) (U K : Set (V n)) (G₀ G₁ : V n → Matrix r r ℂ) (ρ : V n → ℝ) (c : ℝ), IsOpen U → IsCompact K → K ⊆ U → (∀ v ∈ U, ∀ a ∈ S, ‖v a‖ ≤ 1 / 2) → (∀ v ∈ U, MContDiffAt ∞ G₀ v ∧ IsUnit (G₀ v).det) → (∀ v ∈ offHyp S U, MContDiffAt ∞ G₁ v ∧ IsUnit (G₁ v).det) → (∀ v ∈ offHyp S U, ∀ a i j, ‖conn G₁ v (coordVec a) i j‖ * poinWt S v a ≤ c) → (∀ v ∈ offHyp S U, ∀ a b i j, ‖curv G₁ v (coordVec a) (coordVec b) i j‖ * (poinWt S v a * poinWt S v b) ≤ c) → ContDiffOn ℝ ∞ ρ U → (∀ v ∈ U, v ∉ K → ρ v = 0) → IntegrableOn (corrC ρ G₀ G₁) (offHyp S U) := by sorry

-- Prove2me | Theorems.hex_b7.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_quad_bGram_ea4c22357940
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_quad_bGram_ea4c22357940
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:03:55.854541+00:00
-- url     : https://prove2.me/theorems/b7eba1ee-f058-54ea-9813-15655f3a0511
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison quad b Gram ea4c22357940: P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison quad b Gram ea4c22357940
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison quad b Gram ea4c22357940 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Real Gram Comparison quad b Gram ea4c22357940 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRealGramComparison.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PRealGramComparison.lean#L50-L53

import Mathlib
import Definitions.hex_7c.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsRealGramComparison
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_2e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_MatrixCharts_DetIneq
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_74.hex_93.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_BergmanDerivSt
import Definitions.hex_e7.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PRealGramComparison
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.RealGramComparison
open MvPolynomial MeasureTheory Filter Asymptotics Module ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder ComplexConjugate Matrix
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_quad_bGram_ea4c22357940 {X : Type*} [MeasurableSpace X] (μ : Measure X) {r : ℕ} (s : Fin r → X → ℂ) (w : X → ℝ)
    (hint : ∀ i j, Integrable (fun x => starRingEnd ℂ (s i x) * s j x * (w x : ℂ)) μ) (c : Fin r → ℂ) :
    (star c ⬝ᵥ (bGram μ s w *ᵥ c)).re = bNormSq μ s w c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«RealGramComparison».«quad_bGram» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_RealGramComparison_quad_bGram_ea4c22357940

-- Prove2me | Theorems.hex_5e.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_continuous_diff_fa5ddcc21820
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_continuous_diff_fa5ddcc21820
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:03:35.13747+00:00
-- url     : https://prove2.me/theorems/5ed9d07f-bd96-586a-83a0-76efa9f5d19e
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change continuous diff fa5ddcc21820: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change co
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change continuous diff fa5ddcc21820 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change continuous diff fa5ddcc21820 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockComplexGramMetricChange.lean#L82-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockComplexGramMetricChange.lean#L82-L97

import Mathlib
import Definitions.hex_0e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockComplexGramMetricChange
import Definitions.hex_51.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionMetricPair
import Definitions.hex_5c.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionFormsIndependent
import Definitions.hex_da.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionDegree
import Definitions.hex_0b.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockComplexGramMetricChange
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Filter
  Asymptotics
open scoped ComplexConjugate Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockComplexGramMetricChange
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_continuous_diff_fa5ddcc21820 {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {L : HolLineBundle A}
    (W₁ W₀ : Weight L) : Continuous (Weight.diff W₁ W₀) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockComplexGramMetricChange».«continuous_diff» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_continuous_diff_fa5ddcc21820

-- Prove2me | Theorems.hex_a9.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_eval_torus_5b6854e4870d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_eval_torus_5b6854e4870d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:03:20.692194+00:00
-- url     : https://prove2.me/theorems/a97596bc-9f5c-506b-8b19-d72aa1f4eb77
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change eval torus 5b6854e4870d: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change eval to
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change eval torus 5b6854e4870d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change eval torus 5b6854e4870d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockComplexGramMetricChange.lean#L23-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockComplexGramMetricChange.lean#L23-L35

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_eval_torus_5b6854e4870d {F : MvPolynomial (Σ k, ι k) ℂ} {k₀ : K} {n : ℕ} (hF : IsMultiHomog F (blockDeg k₀ n))
    (c : K → ℂ) (z : (Σ k, ι k) → ℂ) :
    eval (fun p => c p.1 * z p) F = c k₀ ^ n * eval z F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockComplexGramMetricChange».«eval_torus» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_eval_torus_5b6854e4870d

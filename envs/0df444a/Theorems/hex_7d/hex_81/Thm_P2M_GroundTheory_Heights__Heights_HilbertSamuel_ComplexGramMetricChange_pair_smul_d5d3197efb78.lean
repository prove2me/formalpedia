-- Prove2me | Theorems.hex_7d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_pair_smul_d5d3197efb78
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_pair_smul_d5d3197efb78
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:03:59.369003+00:00
-- url     : https://prove2.me/theorems/7d815a5f-8cf5-50da-8179-645dec32c532
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Complex Gram Metric Change pair smul d5d3197efb78: P2 M Ground Theory Heights  Heights Hilbert Samuel Complex Gram Metric Change pair smul d5d3197efb
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Complex Gram Metric Change pair smul d5d3197efb78 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Complex Gram Metric Change pair smul d5d3197efb78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComplexGramMetricChange.lean#L40-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComplexGramMetricChange.lean#L40-L60

import Mathlib
import Definitions.hex_f2.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexGramMetricChange
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_71.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMetricPair
import Definitions.hex_2d.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionFormsIndependent
import Definitions.hex_72.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionDegree
import Definitions.hex_01.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComplexGramMetricChange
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Asymptotics
open scoped ComplexConjugate Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ComplexGramMetricChange
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_pair_smul_d5d3197efb78 (m : ConeMetric ℂ (Ix κ)) {z : Ix κ → ℂ} (hz : z ≠ 0) {c : ℂ} (hc : c ≠ 0) {n : ℕ}
    {b b' : MvPolynomial (Ix κ) ℚ} (hb : b.IsHomogeneous n) (hb' : b'.IsHomogeneous n) :
    eval (c • z) (map (algebraMap ℚ ℂ) b) * conj (eval (c • z) (map (algebraMap ℚ ℂ) b')) *
        ((Real.exp (-(n : ℝ) * (2 * Real.log (m.ρ (c • z)))) : ℝ) : ℂ) = pairVal m n b b' z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ComplexGramMetricChange».«pair_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_pair_smul_d5d3197efb78

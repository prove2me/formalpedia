-- Prove2me | Theorems.hex_6d.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_eval_smul_of_homog_c32d2adf116a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_eval_smul_of_homog_c32d2adf116a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:03:23.859291+00:00
-- url     : https://prove2.me/theorems/6df5a966-6547-5853-9260-264360d455c6
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Complex Gram Metric Change eval smul of homog c32d2adf116a: P2 M Ground Theory Heights  Heights Hilbert Samuel Complex Gram Metric Change eval smul o
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Complex Gram Metric Change eval smul of homog c32d2adf116a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Complex Gram Metric Change eval smul of homog c32d2adf116a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComplexGramMetricChange.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PComplexGramMetricChange.lean#L22-L33

import Mathlib
import Definitions.hex_f2.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComplexGramMetricChange
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_71.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionMetricPair
import Definitions.hex_2d.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionFormsIndependent
import Definitions.hex_72.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionDegree
import Definitions.hex_01.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComplexGramMetricChange
import Theorems.hex_22.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_eval_smul_of_homog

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_eval_smul_of_homog_c32d2adf116a {ι : Type*} {F : MvPolynomial ι ℂ} {n : ℕ} (hF : F.IsHomogeneous n) (c : ℂ)
    (z : ι → ℂ) : eval (c • z) F = c ^ n * eval z F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ComplexGramMetricChange».«eval_smul_of_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ComplexGramMetricChange_eval_smul_of_homog_c32d2adf116a

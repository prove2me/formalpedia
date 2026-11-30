-- Prove2me | Theorems.hex_73.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_isMultiHomog_mapC_1aa1c2c03cf2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_isMultiHomog_mapC_1aa1c2c03cf2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:03:20.691606+00:00
-- url     : https://prove2.me/theorems/739f546d-d095-509c-b7a9-10407b070b03
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change is Multi Homog map C 1aa1c2c03cf2: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Chan
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change is Multi Homog map C 1aa1c2c03cf2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change is Multi Homog map C 1aa1c2c03cf2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockComplexGramMetricChange.lean#L40-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockComplexGramMetricChange.lean#L40-L41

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_isMultiHomog_mapC_1aa1c2c03cf2 {b : MvPolynomial (Σ k, ι k) ℚ} {a : K → ℕ} (hb : IsMultiHomog b a) :
    IsMultiHomog (map (algebraMap ℚ ℂ) b) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockComplexGramMetricChange».«isMultiHomog_mapC» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_isMultiHomog_mapC_1aa1c2c03cf2

-- Prove2me | Theorems.hex_b2.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_isMultiHomog_zero_fe48e64ea935
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_isMultiHomog_zero_fe48e64ea935
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:21:43.67227+00:00
-- url     : https://prove2.me/theorems/b23883aa-1229-5167-84b7-0645fe340fad
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section is Multi Homog zero fe48e64ea935: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section is Multi
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section is Multi Homog zero fe48e64ea935 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section is Multi Homog zero fe48e64ea935 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean#L22-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean#L22-L24

import Mathlib
import Definitions.hex_71.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedEffectiveSection
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_96.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_DivCycleEqZeroOfFormNotMem
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_d9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedEffectiveSection
import Theorems.hex_ea.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_zero_48fd3347fd23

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.GeneratedEffectiveSection
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_isMultiHomog_zero_fe48e64ea935 (a : K → ℕ) : IsMultiHomog (0 : MRingOver F ι) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedEffectiveSection».«isMultiHomog_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_isMultiHomog_zero_fe48e64ea935

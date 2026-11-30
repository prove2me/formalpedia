-- Prove2me | Theorems.hex_b2.hex_54.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_cellRes_34fbd533e4c1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_cellRes_34fbd533e4c1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:05.37372+00:00
-- url     : https://prove2.me/theorems/b2540574-3bed-5c9d-ac63-256f2c986aff
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac cell Res 34fbd533e4c1: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac cel
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac cell Res 34fbd533e4c1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac cell Res 34fbd533e4c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean#L133-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean#L133-L137

import Mathlib
import Definitions.hex_71.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedEffectiveSection
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_96.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_DivCycleEqZeroOfFormNotMem
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_d9.hex_52.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGeneratedEffectiveSection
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
variable {V : Ideal (MRingOver F ι)}
variable [V.IsPrime]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_cellRes_34fbd533e4c1 {J I : ∀ k, Finset (ι k)} (h : KH.cellMon F J ≤ KH.cellMon F I)
    (hI : KH.cellMon F I ≤ V.primeCompl) (x : LocalizedModule (KH.cellMon F J) (MRingOver F ι ⧸ V)) :
    toFrac _ hI (KH.cellRes F (MRingOver F ι ⧸ V) J I x) = toFrac _ (h.trans hI) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedEffectiveSection».«toFrac_cellRes» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_cellRes_34fbd533e4c1

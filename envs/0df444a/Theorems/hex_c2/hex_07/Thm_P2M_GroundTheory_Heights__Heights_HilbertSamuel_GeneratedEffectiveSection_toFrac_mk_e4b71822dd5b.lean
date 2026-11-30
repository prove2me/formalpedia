-- Prove2me | Theorems.hex_c2.hex_07.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_mk_e4b71822dd5b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_mk_e4b71822dd5b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:14:59.014039+00:00
-- url     : https://prove2.me/theorems/c207eca8-5fb4-56e2-98c9-e391ec2ee5c1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac mk e4b71822dd5b: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac mk e4b718
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac mk e4b71822dd5b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac mk e4b71822dd5b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean#L128-L131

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_mk_e4b71822dd5b (T : Submonoid (MRingOver F ι)) (hT : T ≤ V.primeCompl) (m : MRingOver F ι ⧸ V) (t : T) :
    toFrac T hT (LocalizedModule.mk m t) = algebraMap _ (FractionRing (MRingOver F ι ⧸ V)) m /
      algebraMap _ (FractionRing (MRingOver F ι ⧸ V)) (Ideal.Quotient.mk V (t : MRingOver F ι)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedEffectiveSection».«toFrac_mk» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_mk_e4b71822dd5b

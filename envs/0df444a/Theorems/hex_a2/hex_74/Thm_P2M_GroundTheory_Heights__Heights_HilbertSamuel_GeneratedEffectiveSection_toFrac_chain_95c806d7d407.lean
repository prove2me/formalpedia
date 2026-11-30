-- Prove2me | Theorems.hex_a2.hex_74.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_chain_95c806d7d407
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_chain_95c806d7d407
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:23:03.122722+00:00
-- url     : https://prove2.me/theorems/a27497ad-6c11-5a66-970d-4df9d558e60c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac chain 95c806d7d407: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac chain
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac chain 95c806d7d407 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac chain 95c806d7d407 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean#L300-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean#L300-L332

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_chain_95c806d7d407 {z : KH.CechC F ι (MRingOver F ι ⧸ V) 0}
    (hz : KH.cechD F ι (MRingOver F ι ⧸ V) 0 z = 0) (i : ∀ k, ι k)
    (hi : ∀ l, (X ⟨l, i l⟩ : MRingOver F ι) ∉ V) (c : ∀ k, ι k)
    (hc : ∀ l, (X ⟨l, c l⟩ : MRingOver F ι) ∉ V) :
    toFrac _ (chart_le hc) (z (chart c)) = toFrac _ (chart_le hi) (z (chart i)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedEffectiveSection».«toFrac_chain» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_chain_95c806d7d407

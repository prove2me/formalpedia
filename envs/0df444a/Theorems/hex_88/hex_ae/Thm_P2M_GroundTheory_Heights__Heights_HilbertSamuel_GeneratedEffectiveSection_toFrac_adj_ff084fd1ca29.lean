-- Prove2me | Theorems.hex_88.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_adj_ff084fd1ca29
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_adj_ff084fd1ca29
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:24:36.22347+00:00
-- url     : https://prove2.me/theorems/88ae8451-9c70-4969-80ac-ad5de752cd6d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac adj ff084fd1ca29: P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac adj ff08
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac adj ff084fd1ca29 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Generated Effective Section to Frac adj ff084fd1ca29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean#L263-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PGeneratedEffectiveSection.lean#L263-L298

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_adj_ff084fd1ca29 {z : KH.CechC F ι (MRingOver F ι ⧸ V) 0}
    (hz : KH.cechD F ι (MRingOver F ι ⧸ V) 0 z = 0) (c c' : ∀ k, ι k) (k : K) (j : ι k)
    (hc' : c' = Function.update c k j) (hc : ∀ l, (X ⟨l, c l⟩ : MRingOver F ι) ∉ V)
    (hj : (X ⟨k, j⟩ : MRingOver F ι) ∉ V) (h₁ : KH.cellMon F (chart c).1 ≤ V.primeCompl)
    (h₂ : KH.cellMon F (chart c').1 ≤ V.primeCompl) :
    toFrac _ h₁ (z (chart c)) = toFrac _ h₂ (z (chart c')) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«GeneratedEffectiveSection».«toFrac_adj» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_GeneratedEffectiveSection_toFrac_adj_ff084fd1ca29

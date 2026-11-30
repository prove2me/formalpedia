-- Prove2me | Theorems.hex_ae.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_embed_mem_cechBc_cdab47618b78
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_embed_mem_cechBc_cdab47618b78
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:17:22.033318+00:00
-- url     : https://prove2.me/theorems/ae5e6701-4566-58b9-88bb-a40d4b1c2ec6
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHTheorem SFree embed mem cech Bc cdab47618b78: P2 M Ground Theory Heights  Heights Kleiman KHTheorem SFree embed mem cech Bc cdab47618b78
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHTheorem SFree embed mem cech Bc cdab47618b78 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHTheorem SFree embed mem cech Bc cdab47618b78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSFree.lean#L33-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHTheoremSFree.lean#L33-L44

import Mathlib
import Definitions.hex_27.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeEmbedSt
import Definitions.hex_81.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeDecompSt
import Definitions.hex_95.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeIndepSt
import Definitions.hex_4e.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHCombContractSt
import Definitions.hex_78.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHCombCyclicSt
import Definitions.hex_08.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeBadFiniteSt
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_d8.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KHFree
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremSFree
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_embed_mem_cechBc_cdab47618b78 (hE : KHFreeEmbed.Statement) {a : (Σ k, ι k) → ℤ} {c d : K → ℤ}
    (ha : blockSum a = c + d) {n : ℕ} {b : CombC S (negSet a) n} (hb : b ∈ combB S (negSet a) n) :
    embed S a n b ∈ KH.cechBc ι (fun c => KH.quotPart S (⊥ : Ideal (MRingOver S ι)) (c + d)) c n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHTheoremSFree».«embed_mem_cechBc» := P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremSFree_embed_mem_cechBc_cdab47618b78

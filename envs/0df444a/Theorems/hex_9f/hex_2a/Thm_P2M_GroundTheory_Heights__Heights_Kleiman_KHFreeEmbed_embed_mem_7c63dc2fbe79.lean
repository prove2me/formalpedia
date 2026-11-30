-- Prove2me | Theorems.hex_9f.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHFreeEmbed_embed_mem_7c63dc2fbe79
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHFreeEmbed_embed_mem_7c63dc2fbe79
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:29:35.070878+00:00
-- url     : https://prove2.me/theorems/9f2a076e-69d1-5304-a7cf-b0382f2acd73
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHFree Embed embed mem 7c63dc2fbe79: P2 M Ground Theory Heights  Heights Kleiman KHFree Embed embed mem 7c63dc2fbe79
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHFree Embed embed mem 7c63dc2fbe79 construction uses the P2 M Ground Theory Heights  Heights Kleiman KHFree Embed embed mem 7c63dc2fbe79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHFreeEmbed.lean#L128-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHFreeEmbed.lean#L128-L146

import Mathlib
import Definitions.hex_27.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_KHFreeEmbedSt
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_2e.hex_45.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHFreeEmbed
import Theorems.hex_8c.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellMon_mono_db6bb9ec07e6
import Theorems.hex_d5.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellRes_mk_8366d4b2abcb
import Theorems.hex_79.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_isMultiHomog_monomial_12fabbdf9bde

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
open GroundTheory.Heights₂.Heights.HilbertSamuel.GenTwistGenerated (cellRes_mk cellMon_mono isMultiHomog_monomial)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHFreeEmbed
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type} [∀ k, Fintype (ι k)]
  [∀ k, LinearOrder (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHFreeEmbed_embed_mem_7c63dc2fbe79 (a : (Σ k, ι k) → ℤ) (c d : K → ℤ) (h : blockSum a = c + d) (n : ℕ)
    (f : CombC S (negSet a) n) :
    embed S a n f ∈ KH.cechCc ι (fun c => KH.quotPart S (⊥ : Ideal (MRingOver S ι)) (c + d)) c n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHFreeEmbed».«embed_mem» := P2M_GroundTheory_Heights__Heights_Kleiman_KHFreeEmbed_embed_mem_7c63dc2fbe79

-- Prove2me | Theorems.hex_d6.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_KHFreeEmbed_full_f098442f332b
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_KHFreeEmbed_full_f098442f332b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:44:38.247477+00:00
-- url     : https://prove2.me/theorems/d6b9b11c-0e5b-5886-8a66-88a848f430fe
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman KHFree Embed full f098442f332b: P2 M Ground Theory Heights  Heights Kleiman KHFree Embed full f098442f332b
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman KHFree Embed full f098442f332b construction uses the P2 M Ground Theory Heights  Heights Kleiman KHFree Embed full f098442f332b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHFreeEmbed.lean#L169-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/PKHFreeEmbed.lean#L169-L171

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_KHFreeEmbed_full_f098442f332b : KHFreeEmbed.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«KHFreeEmbed».«full» := P2M_GroundTheory_Heights__Heights_Kleiman_KHFreeEmbed_full_f098442f332b

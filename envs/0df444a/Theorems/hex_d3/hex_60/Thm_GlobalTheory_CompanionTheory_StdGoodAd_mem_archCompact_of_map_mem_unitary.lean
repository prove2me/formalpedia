-- Prove2me | Theorems.hex_d3.hex_60.Thm_GlobalTheory_CompanionTheory_StdGoodAd_mem_archCompact_of_map_mem_unitary
-- name    : GlobalTheory.CompanionTheory.StdGoodAd.mem_archCompact_of_map_mem_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:02:07.703374+00:00
-- url     : https://prove2.me/theorems/d36005a1-2dff-5389-a0fb-ad5ac5b6348f
-- title:
--   Std Good Ad: mem arch Compact of map mem unitary
-- statement:
--   The Std Good Ad construction uses the mem arch Compact of map mem unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L87-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L87-L103

import Mathlib
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_cd.hex_c1.Def_GroundTheory_AutomorphicForms_ReductionIwasawa
import Definitions.hex_1a.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSectionGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped NumberField.AdeleRing
open PositivityTheory.RgEis GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.StdGoodAd
variable {K : Type*} [Field K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.StdGoodAd.mem_archCompact_of_map_mem_unitary (w : InfinitePlace K) {k : GL (Fin n) w.Completion}
    (hk : (k : Matrix (Fin n) (Fin n) w.Completion).map
      (InfinitePlace.Completion.extensionEmbedding w) ∈ unitaryGroup (Fin n) ℂ) :
    k ∈ archCompact w := by sorry

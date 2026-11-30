-- Prove2me | Theorems.hex_d1.hex_58.Thm_GlobalTheory_CompanionTheory_StdGoodAd_map_mem_unitary_of_mem_archCompact
-- name    : GlobalTheory.CompanionTheory.StdGoodAd.map_mem_unitary_of_mem_archCompact
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:02:07.883384+00:00
-- url     : https://prove2.me/theorems/d1584e9d-2faf-52c7-b7c1-ee092f152ef0
-- title:
--   Std Good Ad: map mem unitary of mem arch Compact
-- statement:
--   The Std Good Ad construction uses the map mem unitary of mem arch Compact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L66-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L66-L85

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

theorem GlobalTheory.CompanionTheory.StdGoodAd.map_mem_unitary_of_mem_archCompact (w : InfinitePlace K) {k : GL (Fin n) w.Completion}
    (hk : k ∈ archCompact w) :
    (k : Matrix (Fin n) (Fin n) w.Completion).map (InfinitePlace.Completion.extensionEmbedding w) ∈
      unitaryGroup (Fin n) ℂ := by sorry

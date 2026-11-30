-- Prove2me | Theorems.hex_bb.hex_37.Thm_GlobalTheory_CompanionTheory_StdGoodAd_mem_kGL_fin_iff
-- name    : GlobalTheory.CompanionTheory.StdGoodAd.mem_kGL_fin_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:35:46.676502+00:00
-- url     : https://prove2.me/theorems/bb378e40-55b9-5391-8eaa-6f7ade9a6d2f
-- title:
--   Std Good Ad: mem k GL fin iff
-- statement:
--   The Std Good Ad construction uses the mem k GL fin iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L122-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L122-L144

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
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.StdGoodAd.mem_kGL_fin_iff {k : GL (Fin n) 𝔸[K]} : k ∈ (adStd K).kGL (Fin n) ↔ k ∈ maxCompact := by sorry

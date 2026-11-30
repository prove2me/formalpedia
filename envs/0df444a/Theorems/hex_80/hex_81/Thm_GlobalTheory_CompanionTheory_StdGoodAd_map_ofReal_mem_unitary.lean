-- Prove2me | Theorems.hex_80.hex_81.Thm_GlobalTheory_CompanionTheory_StdGoodAd_map_ofReal_mem_unitary
-- name    : GlobalTheory.CompanionTheory.StdGoodAd.map_ofReal_mem_unitary
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:02:11.440296+00:00
-- url     : https://prove2.me/theorems/80817abd-cafb-54c5-bf07-6263c6afdfca
-- title:
--   Std Good Ad: map of Real mem unitary
-- statement:
--   The Std Good Ad construction uses the map of Real mem unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L52-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L52-L58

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
variable {E 𝕜 : Type*} [NormedField E] [RCLike 𝕜] {n : ℕ}

theorem GlobalTheory.CompanionTheory.StdGoodAd.map_ofReal_mem_unitary {U : Matrix (Fin n) (Fin n) ℝ} (hU : U ∈ unitaryGroup (Fin n) ℝ) :
    U.map (algebraMap ℝ ℂ) ∈ unitaryGroup (Fin n) ℂ := by sorry

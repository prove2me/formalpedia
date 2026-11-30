-- Prove2me | Theorems.hex_ab.hex_91.Thm_GlobalTheory_CompanionTheory_StdGoodAd_re_mem_kGL
-- name    : GlobalTheory.CompanionTheory.StdGoodAd.re_mem_kGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:35:18.397551+00:00
-- url     : https://prove2.me/theorems/ab9129f3-9459-51db-b882-79da9d87a285
-- title:
--   Std Good Ad: re mem k GL
-- statement:
--   The Std Good Ad construction uses the re mem k GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L181-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L181-L192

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
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.StdGoodAd.re_mem_kGL {E : Type} [Field E] (A : Ad E R) (e : ι ≃ κ) {g : GL ι R}
    (hg : g ∈ A.kGL ι) : re R e g ∈ A.kGL κ := by sorry

-- Prove2me | Theorems.hex_63.hex_07.Thm_GlobalTheory_CompanionTheory_StdGoodAd_exists_equiv_first
-- name    : GlobalTheory.CompanionTheory.StdGoodAd.exists_equiv_first
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:02:06.55922+00:00
-- url     : https://prove2.me/theorems/630798e0-8688-5878-bf2a-2af70bbe4b0d
-- title:
--   Std Good Ad: exists equiv first
-- statement:
--   The Std Good Ad construction uses the exists equiv first property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L194-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L194-L205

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

theorem GlobalTheory.CompanionTheory.StdGoodAd.exists_equiv_first (s : Set ι) :
    ∃ (n : ℕ) (e : ι ≃ Fin n), ∀ r c, r ∉ s → c ∈ s → e c < e r := by sorry

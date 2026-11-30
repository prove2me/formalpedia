-- Prove2me | Theorems.hex_d7.hex_0a.Thm_GlobalTheory_CompanionTheory_StdGoodAd_mem_kGL_iff
-- name    : GlobalTheory.CompanionTheory.StdGoodAd.mem_kGL_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:35:45.599141+00:00
-- url     : https://prove2.me/theorems/d70aac03-be1a-5009-9165-58acf932ddce
-- title:
--   Std Good Ad: mem k GL iff
-- statement:
--   The Std Good Ad construction uses the mem k GL iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L116-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StandardSectionGood.lean#L116-L120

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

theorem GlobalTheory.CompanionTheory.StdGoodAd.mem_kGL_iff {E R : Type} [Field E] [CommRing R] (A : Ad E R) {ι : Type} [Fintype ι]
    [DecidableEq ι] {k : GL ι R} :
    k ∈ A.kGL ι ↔ (∀ r c, (k : Matrix ι ι R) r c ∈ A.O ∧ ((k⁻¹ : GL ι R) : Matrix ι ι R) r c ∈ A.O) ∧
      ∀ w, (k : Matrix ι ι R).map (A.φ w) ∈ Matrix.unitaryGroup ι ℂ := by sorry

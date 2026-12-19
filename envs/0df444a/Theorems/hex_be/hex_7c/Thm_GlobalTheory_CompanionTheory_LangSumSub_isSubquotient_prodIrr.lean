-- Prove2me | Theorems.hex_be.hex_7c.Thm_GlobalTheory_CompanionTheory_LangSumSub_isSubquotient_prodIrr
-- name    : GlobalTheory.CompanionTheory.LangSumSub.isSubquotient_prodIrr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:36:40.132219+00:00
-- url     : https://prove2.me/theorems/be7c9d00-ee55-5ec0-9eba-1f0630db978d
-- title:
--   Lang Sum Sub: is Subquotient prod Irr
-- statement:
--   The Lang Sum Sub construction uses the is Subquotient prod Irr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LanglandsSumSubquotientProduct.lean#L33-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LanglandsSumSubquotientProduct.lean#L33-L69

import Mathlib
import Definitions.hex_46.hex_3b.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyInterleaving_LInjective
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_cb.hex_40.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NonemptyEquivParIndZero_c8508f005ecf5534
import Definitions.hex_2f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductIrreducibleFiniteLength
import Definitions.hex_c3.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsMutualShuffleEqStatement
import Definitions.hex_72.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductLanglandsSubquotientSegmentsStatement
import Definitions.hex_87.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsClassificationOrderFreeEquivStatement
import Definitions.hex_9a.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedFormsInterleaveSumStatement
import Definitions.hex_44.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentProductWordInShuffleStatement
import Definitions.hex_ae.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursIrreducibleSubquotientStatement
import Definitions.hex_43.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursProductInterleaveStatement
import Definitions.hex_25.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WordOccursOfSubquotientStatement
import Definitions.hex_01.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedWordLettersCuspidalStatement
import Definitions.hex_0e.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsRepOrderedWordOccursStatement
import Definitions.hex_15.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSumSubquotientProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.M
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LangSumSub
set_option maxHeartbeats 1000000

theorem GlobalTheory.CompanionTheory.LangSumSub.isSubquotient_prodIrr {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (hSoc : LSocleGL k)
    (hSeg : LSegJacquet k) (hFree : LOrderFree k) (hEx : ∀ x : IrrGL k, ∃ 𝔪 : Multiset (Segment k), IsL 𝔪 x.rep)
    (𝔪 𝔫 : Multiset (Segment k)) (x : Fin 2 → IrrGL k) (y : IrrGL k) (hd : ∑ a, (x a).1 = y.1)
    (h0 : IsL 𝔪 (x 0).rep) (h1 : IsL 𝔫 (x 1).rep) (hy : IsL (𝔪 + 𝔫) y.rep) : IsSubquotient y.rep (prodIrr x hd) := by sorry

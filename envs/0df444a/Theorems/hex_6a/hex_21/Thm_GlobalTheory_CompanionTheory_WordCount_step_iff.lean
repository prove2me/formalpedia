-- Prove2me | Theorems.hex_6a.hex_21.Thm_GlobalTheory_CompanionTheory_WordCount_step_iff
-- name    : GlobalTheory.CompanionTheory.WordCount.step_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:55:03.944254+00:00
-- url     : https://prove2.me/theorems/6a2118cb-7cd7-534d-96f6-b5b385663406
-- title:
--   Word Count: step iff
-- statement:
--   The Word Count construction uses the step iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CanonicalShuffleCountProduct.lean#L105-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CanonicalShuffleCountProduct.lean#L105-L129

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ba.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducibleStatement
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_95.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CanonicalShuffleCountProduct
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_f7.hex_10.Thm_GlobalTheory_JHMult_step_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WordCount
variable {α : Type*}

theorem GlobalTheory.CompanionTheory.WordCount.step_iff {ι : Type*} [DecidableEq ι] (R E : ι → List α) (j : ι) (a : α) :
    (∀ i, (if j = i then a :: R i else R i) = E i) ↔
      (E j).head? = some a ∧ ∀ i, R i = Function.update E j (E j).tail i := by sorry

-- Prove2me | Theorems.hex_db.hex_5d.Thm_GlobalTheory_CompanionTheory_WhitRank_finrank_eq_prod_of_nonempty_equiv
-- name    : GlobalTheory.CompanionTheory.WhitRank.finrank_eq_prod_of_nonempty_equiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:08:09.482897+00:00
-- url     : https://prove2.me/theorems/db5d8dd3-dc83-5f05-ad07-e56a9c889a5e
-- title:
--   Whit Rank: finrank eq prod of nonempty equiv
-- statement:
--   The Whit Rank construction uses the finrank eq prod of nonempty equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinrankEqProdOfNonemptyEquiv.lean#L18-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FinrankEqProdOfNonemptyEquiv.lean#L18-L22

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_f2.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinrankEqProdOfNonemptyEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WhitRank

theorem GlobalTheory.CompanionTheory.WhitRank.finrank_eq_prod_of_nonempty_equiv {ι A : Type} [Fintype ι] [AddCommGroup A] [Module ℂ A] (E : ι → Type)
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℂ (E i)] (e : Nonempty (A ≃ₗ[ℂ] ⨂[ℂ] i, E i)) :
    Module.finrank ℂ A = ∏ i, Module.finrank ℂ (E i) := by sorry

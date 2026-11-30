-- Prove2me | Theorems.hex_ab.hex_47.Thm_GlobalTheory_CompanionTheory_Rodier_OpenFactor_lt_of_blk_lt
-- name    : GlobalTheory.CompanionTheory.Rodier.OpenFactor.lt_of_blk_lt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T05:20:44.937198+00:00
-- url     : https://prove2.me/theorems/ab47f06e-1b7f-5a8c-b1fe-937cf19b26a8
-- title:
--   Open Factor: lt of blk lt
-- statement:
--   The Open Factor construction uses the lt of blk lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentRadicalDecompositionNormal.lean#L18-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnipotentRadicalDecompositionNormal.lean#L18-L30

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_1b.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentRadicalDecompositionNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir.Leib GlobalTheory.CompanionTheory.Rodier
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.OpenFactor

theorem GlobalTheory.CompanionTheory.Rodier.OpenFactor.lt_of_blk_lt {h N : ℕ} (d : Fin h → ℕ) (hd : ∑ a, d a = N) {p q : Fin N}
    (hb : blk (stdBlocks d hd) (wOpen d hd p) < blk (stdBlocks d hd) (wOpen d hd q)) : q < p := by sorry

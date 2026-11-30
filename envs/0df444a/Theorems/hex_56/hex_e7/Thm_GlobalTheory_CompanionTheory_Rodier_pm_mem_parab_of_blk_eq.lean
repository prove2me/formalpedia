-- Prove2me | Theorems.hex_56.hex_e7.Thm_GlobalTheory_CompanionTheory_Rodier_pm_mem_parab_of_blk_eq
-- name    : GlobalTheory.CompanionTheory.Rodier.pm_mem_parab_of_blk_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:14:26.153772+00:00
-- url     : https://prove2.me/theorems/56e75793-81c3-54f5-83fb-0ee62377beb9
-- title:
--   Rodier: pm mem parab of blk eq
-- statement:
--   The Rodier construction uses the pm mem parab of blk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdjacentDescentOrOpenCell.lean#L33-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AdjacentDescentOrOpenCell.lean#L33-L48

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_07.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentDescentOrOpenCell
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier

theorem GlobalTheory.CompanionTheory.Rodier.pm_mem_parab_of_blk_eq (k : Type) [Field k] {h N : ℕ} (d : Fin h → ℕ) (hd : ∑ a, d a = N)
    (v : Equiv.Perm (Fin N)) (hv : ∀ q, blk (stdBlocks d hd) (v q) = blk (stdBlocks d hd) q) :
    pm k v ∈ parab k (stdBlocks d hd) := by sorry

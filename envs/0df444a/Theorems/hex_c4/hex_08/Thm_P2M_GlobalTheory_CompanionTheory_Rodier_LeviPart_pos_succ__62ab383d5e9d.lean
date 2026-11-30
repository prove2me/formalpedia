-- Prove2me | Theorems.hex_c4.hex_08.Thm_P2M_GlobalTheory_CompanionTheory_Rodier_LeviPart_pos_succ__62ab383d5e9d
-- name    : P2M_GlobalTheory_CompanionTheory_Rodier_LeviPart_pos_succ__62ab383d5e9d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:19:14.60816+00:00
-- url     : https://prove2.me/theorems/c4085a67-e22b-5349-9015-99ee53d2edcd
-- title:
--   P2 M Global Theory Companion Theory Rodier Levi Part pos succ  62ab383d5e9d: P2 M Global Theory Companion Theory Rodier Levi Part pos succ  62ab383d5e9d
-- statement:
--   The P2 M Global Theory Companion Theory Rodier Levi Part pos succ  62ab383d5e9d construction uses the P2 M Global Theory Companion Theory Rodier Levi Part pos succ  62ab383d5e9d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenCellLeviUnipotentConjugation.lean#L75-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OpenCellLeviUnipotentConjugation.lean#L75-L84

import Mathlib
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_65.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenFns
import Definitions.hex_40.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellLeviUnipotentConjugation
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.Rodier.LeviPart
variable {h N : ℕ} (d : Fin h → ℕ) (hd : ∑ a, d a = N)

theorem P2M_GlobalTheory_CompanionTheory_Rodier_LeviPart_pos_succ__62ab383d5e9d (a : Fin h) (i j : Fin (d a)) (hij : (pos d hd ⟨a, j⟩ : ℕ) = pos d hd ⟨a, i⟩ + 1) :
    (j : ℕ) = i + 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Rodier».«LeviPart».«pos_succ'» := P2M_GlobalTheory_CompanionTheory_Rodier_LeviPart_pos_succ__62ab383d5e9d

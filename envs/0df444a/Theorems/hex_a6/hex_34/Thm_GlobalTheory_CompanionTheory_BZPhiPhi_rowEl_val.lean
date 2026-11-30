-- Prove2me | Theorems.hex_a6.hex_34.Thm_GlobalTheory_CompanionTheory_BZPhiPhi_rowEl_val
-- name    : GlobalTheory.CompanionTheory.BZPhiPhi.rowEl_val
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:19:56.266858+00:00
-- url     : https://prove2.me/theorems/a634d483-a86e-534c-a403-4ffb52e66ee5
-- title:
--   BZPhi Phi: row El val
-- statement:
--   The BZPhi Phi construction uses the row El val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulInvMemQOfRowQEq.lean#L55-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MulInvMemQOfRowQEq.lean#L55-L56

import Mathlib
import Definitions.hex_8d.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMatMir
import Definitions.hex_92.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulInvMemQOfRowQEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPhi
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.BZPhiPhi.rowEl_val (n : ℕ) (r : Fin (n + 1) → k) (h : (rowMat n r).det ≠ 0) :
    (((rowEl n r h : Mir k (n + 1)) : GL (Fin (n + 2)) k) : Matrix (Fin (n + 2)) (Fin (n + 2)) k) = rowMat n r := by sorry

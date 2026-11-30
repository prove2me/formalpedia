-- Prove2me | Theorems.hex_b0.hex_2a.Thm_GlobalTheory_submatrix_eq_eigenvalues
-- name    : GlobalTheory.submatrix_eq_eigenvalues
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:44:48.67876+00:00
-- url     : https://prove2.me/theorems/b02a4429-c3d6-574f-b811-4eda6a21aa6e
-- title:
--   Global Theory: submatrix eq eigenvalues
-- statement:
--   The Global Theory construction uses the submatrix eq eigenvalues property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L342-L349
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CovolumeBounds/L2OpNormConjTransposeExpMulSignMulExpSubLe.lean#L342-L349

import Mathlib
import Definitions.hex_e0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_L2OpNormConjTransposeExpMulSignMulExpSubLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
open GlobalTheory
variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem GlobalTheory.submatrix_eq_eigenvalues {A : Matrix n n ℂ} (hA : A.IsHermitian) (e : m → n) :
    ∃ Q : Matrix n m ℂ,
      A.submatrix e e = Qᴴ * diagonal (fun k => (hA.eigenvalues k : ℂ)) * Q := by sorry

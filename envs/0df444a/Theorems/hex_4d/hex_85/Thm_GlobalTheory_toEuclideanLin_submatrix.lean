-- Prove2me | Theorems.hex_4d.hex_85.Thm_GlobalTheory_toEuclideanLin_submatrix
-- name    : GlobalTheory.toEuclideanLin_submatrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:42:17.853211+00:00
-- url     : https://prove2.me/theorems/4d850b1a-b673-4c81-9bd1-87d0b2cea474
-- title:
--   Global Theory: to Euclidean Lin submatrix
-- statement:
--   The Global Theory construction uses the to Euclidean Lin submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SingularValuesSubmatrix.lean#L40-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SingularValuesSubmatrix.lean#L40-L47

import Mathlib
import Definitions.hex_11.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SingularValuesSubmatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Module

theorem GlobalTheory.toEuclideanLin_submatrix (p q : ℕ) (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (α : ι ≃ Fin p) (β : κ ≃ Fin q) (B : Matrix (Fin p) (Fin q) ℂ) :
    (Matrix.toEuclideanLin (B.submatrix α β) : EuclideanSpace ℂ κ →ₗ[ℂ] EuclideanSpace ℂ ι) =
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ α.symm).toLinearEquiv.toLinearMap ∘ₗ
        (Matrix.toEuclideanLin B : EuclideanSpace ℂ (Fin q) →ₗ[ℂ] EuclideanSpace ℂ (Fin p)) ∘ₗ
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ β).toLinearEquiv.toLinearMap := by sorry

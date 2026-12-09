-- Prove2me | Theorems.hex_5b.hex_c5.Thm_HKOT23_FiniteSampler_matrix_projector_operator
-- name    : HKOT23.FiniteSampler.matrix_projector_operator
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T16:54:02.137143+00:00
-- url     : https://prove2.me/theorems/5bc57095-dc33-5694-9276-6855444f256c
-- title:
--   Orthogonal matrix projection as a continuous linear map
-- statement:
--   Transfer Hermitian idempotence to the operator norm and show that the orthogonal complement is a contraction.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib

set_option autoImplicit false
set_option linter.all false

open Matrix ContinuousLinearMap InnerProductSpace

theorem HKOT23.FiniteSampler.matrix_projector_operator {I : Type*} [Fintype I] [DecidableEq I] (P : Matrix I I ℂ)
    (hP : P.IsHermitian) (hPP : P*P=P) :
    let T := Matrix.toEuclideanCLM (n := I) (𝕜 := ℂ) P
    T.IsSymmetric ∧ T*T=T ∧ ‖1-T‖ ≤ 1 := by sorry

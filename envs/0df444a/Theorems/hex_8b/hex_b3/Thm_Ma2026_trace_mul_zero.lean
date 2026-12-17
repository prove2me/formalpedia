-- Prove2me | Theorems.hex_8b.hex_b3.Thm_Ma2026_trace_mul_zero
-- name    : Ma2026.trace_mul_zero
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T07:15:10.626642+00:00
-- url     : https://prove2.me/theorems/8bb3553e-01a2-5e9f-94a8-55db226931af
-- title:
--   For positive semidefinite M and N, tr(MN) = 0 forces MN = 0
-- statement:
--   If M and N are complex positive semidefinite matrices with tr(MN) = 0, then MN = 0.
-- source:
--   S. Ma, Minimal real symmetric majorants of Hermitian matrices with applications to Gaussian quantum states, arXiv:2612.24548 (2026), Proof of Theorem 2 (thm-subspaces)

import Definitions.hex_1e.hex_22.Def_Ma2026_Defs
import Mathlib

namespace Ma2026

open Matrix
open scoped ComplexOrder

theorem trace_mul_zero {n : Type*} [Fintype n] [DecidableEq n] (M N : Matrix n n ℂ)
    (hM : M.PosSemidef) (hN : N.PosSemidef) (h : (M * N).trace = 0) : M * N = 0 := by
  sorry

end Ma2026

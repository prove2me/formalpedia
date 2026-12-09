-- Prove2me | Theorems.hex_60.hex_5a.Thm_HKOT23_FiniteSampler_tensor_moment_norm_difference
-- name    : HKOT23.FiniteSampler.tensor_moment_norm_difference
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T01:14:37.151426+00:00
-- url     : https://prove2.me/theorems/605afb03-95da-5f0a-a667-0d92fb885164
-- title:
--   Operator norm perturbation bound for tensor moments
-- statement:
--   For finite matrices of operator norm at most one, the distance between two tensor products is bounded by the sum of distances in their factors.
-- source:
--   Finite tomography implementation for Haah et al., https://arxiv.org/abs/2302.14066, Appendix C

import Mathlib
open Matrix ContinuousLinearMap
open scoped Matrix.Norms.L2Operator Kronecker

theorem HKOT23.FiniteSampler.tensor_moment_norm_difference {I : Type*} [Fintype I] [DecidableEq I]
    (n : ℕ) (A B : Fin n → Matrix I I ℂ) (hA : ∀ i, ‖A i‖ ≤ 1) (hB : ∀ i, ‖B i‖ ≤ 1) :
    ‖Matrix.of (fun x y : Fin n → I => (∏ i, A i (x i) (y i)) - ∏ i, B i (x i) (y i))‖ ≤ ∑ i, ‖A i-B i‖ := by
  sorry

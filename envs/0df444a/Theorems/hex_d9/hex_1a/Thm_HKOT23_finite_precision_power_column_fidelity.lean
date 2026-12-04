-- Prove2me | Theorems.hex_d9.hex_1a.Thm_HKOT23_finite_precision_power_column_fidelity
-- name    : HKOT23.finite_precision_power_column_fidelity
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-03T19:00:03.293363+00:00
-- url     : https://prove2.me/theorems/d91a0a1d-c270-53e4-a766-7940a867d4d8
-- title:
--   A relatively rounded power column retains pure-state fidelity
-- statement:
--   Suppose a Hermitian estimate is within √τ/1000 of the rank-one projector onto a unit vector. Take a maximum-norm column of a sufficiently large integer power and round it with relative Euclidean error at most √τ/48. Its normalization is a unit vector whose overlap magnitude with the target is at least 1−τ. The τ-scale fidelity follows from the squared Euclidean error after phase alignment.
-- source:
--   Haah, Kothari, O’Donnell and Tang, Query-optimal estimation of unitary channels in diamond distance, arXiv:2302.14066v2, Appendix C and finite-precision footnote; deterministic power-column decoder using the proved section5_power_column_estimator.

import Mathlib
import Definitions.hex_00.hex_ae.Def_Section5Verified_Section5PowerColumnRecovery

set_option autoImplicit false
open ContinuousLinearMap InnerProductSpace

theorem HKOT23.finite_precision_power_column_fidelity {d : ℕ} (hd : 1 ≤ d)
    (L : EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))
    (hL : IsSelfAdjoint L) (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1/2) (k : ℕ)
    (hiter : 400*(d:ℝ)/Real.sqrt τ ≤ (2:ℝ)^(k+1))
    (hgood : ‖L-rankOne ℂ u u‖ ≤ Real.sqrt τ/1000)
    (j : Fin d) (hmax : ∀ i, ‖(L^(k+1)) (section5_coordinate_ket i)‖ ≤
      ‖(L^(k+1)) (section5_coordinate_ket j)‖)
    (raw : EuclideanSpace ℂ (Fin d))
    (hraw : ‖raw-(L^(k+1)) (section5_coordinate_ket j)‖ ≤
      (Real.sqrt τ/48) * ‖(L^(k+1)) (section5_coordinate_ket j)‖) :
    ‖NormedSpace.normalize raw‖ = 1 ∧
      1-τ ≤ ‖inner ℂ u (NormedSpace.normalize raw)‖ := by sorry

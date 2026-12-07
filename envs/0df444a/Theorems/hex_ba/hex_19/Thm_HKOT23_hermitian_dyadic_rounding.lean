-- Prove2me | Theorems.hex_ba.hex_19.Thm_HKOT23_hermitian_dyadic_rounding
-- name    : HKOT23.hermitian_dyadic_rounding
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-06T01:19:57.532365+00:00
-- url     : https://prove2.me/theorems/ba19ed44-27e3-5c15-bbe5-348aaf548a1c
-- title:
--   A signed dyadic truncation preserving Hermiticity
-- statement:
--   Truncate the real and imaginary parts of each matrix entry toward zero at a common binary point. The decoded Gaussian-integer matrix is Hermitian and differs from the original in operator norm by at most twice the dimension times the binary rounding unit.
-- source:
--   Finite precision for the rounded estimator of Haah, Kothari, O’Donnell and Tang, arXiv:2302.14066v2, Appendix C.

import Mathlib
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Theorems.hex_24.hex_8a.Thm_HKOT23_BHH_hermitian_operatorNorm_le_row_sum

set_option autoImplicit false
open Matrix
open scoped Matrix.Norms.L2Operator

open Classical in
theorem HKOT23.hermitian_dyadic_rounding
    {d : ℕ} (hd : 0 < d) (f : ℕ) (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.IsHermitian) :
    let s : ℝ := (2:ℝ)^f
    let chop (x : ℝ) : ℤ := if x < 0 then -⌊s*(-x)⌋ else ⌊s*x⌋
    let G : Section5IntegerMatrix d :=
      ⟨fun i j => chop (A i j).re, fun i j => chop (A i j).im⟩
    let B : Matrix (Fin d) (Fin d) ℂ := ((2:ℂ)^f)⁻¹ • G.toRational.toComplex
    B.IsHermitian ∧ ‖B-A‖ ≤ 2*(d:ℝ)/s := by sorry

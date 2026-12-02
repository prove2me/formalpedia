-- Prove2me | Theorems.hex_77.hex_5d.Thm_LL_LowZeroSimple1201_thirteen_low_zero_deriv_ne_zero
-- name    : LL_LowZeroSimple1201.thirteen_low_zero_deriv_ne_zero
-- status  : Open
-- author  : @sthubbar
-- created : 2026-12-01T08:56:17.132282+00:00
-- url     : https://prove2.me/theorems/775db8f3-f316-5757-8c49-1490c90904e0
-- title:
--   The low zero near $1/2 + 0.884i$ is simple, modulus 13
-- statement:
--   For every primitive Dirichlet character $\chi$ modulo $q = 13$ and every complex $\rho$ with $L(\rho,\chi) = 0$ and $|\rho - (\tfrac12 + \tfrac{88396}{100000} i)| < \tfrac{1}{100}$, the derivative $L'(\rho,\chi)$ is nonzero. Here $q$ is a nonzero natural number; the lab file declares it in a variable block, and the statement includes it explicitly.
-- source:
--   H. A. Helfgott, The ternary Goldbach problem, arXiv:1305.2897v4, https://arxiv.org/abs/1305.2897, Section 4.6, page 56; numerical step after D. J. Platt, Computing degree 1 L-functions rigorously, PhD thesis, University of Bristol, 2011

import Mathlib

open Complex

namespace LL_LowZeroSimple1201
variable {q : ℕ} [NeZero q] in
theorem thirteen_low_zero_deriv_ne_zero (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive)
    (hq : q = 13) (ρ : ℂ) (hL : DirichletCharacter.LFunction χ ρ = 0)
    (hd : ‖ρ - ⟨1 / 2, 88396 / 100000⟩‖ < 1 / 100) :
    deriv (DirichletCharacter.LFunction χ) ρ ≠ 0 := by sorry
end LL_LowZeroSimple1201

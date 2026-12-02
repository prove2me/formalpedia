-- Prove2me | Theorems.hex_98.hex_4f.Thm_HKOT23_TraceMoments_operator_norm_eigenvalues
-- name    : HKOT23.TraceMoments.operator_norm_eigenvalues
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:20:01.413843+00:00
-- url     : https://prove2.me/theorems/984f96c3-d856-56da-bdf7-2a857798b670
-- title:
--   The operator norm of a Hermitian matrix is the supremum of its eigenvalue magnitudes
-- statement:
--   For every $n\in\mathbb N$ and Hermitian $A\in\mathbb C^{n\times n}$, let $\lambda_i$ be its real eigenvalue function. Then
--   $$\|A\|_{\rm op}=\|\lambda\|_\infty.$$
--   For a nonempty index set, the right side is $\max_i|\lambda_i|$; for an empty index set it is zero. This supplies the spectral norm identity used in the even trace-moment bounds.
-- source:
--   Local Lean source: `Solutions/HKOT23TraceMoments.lean`, lines 17–32 (module `Solutions.HKOT23TraceMoments`). Local analytic, algebraic, or measurement-law support for HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2); Haar moment and TPE conventions follow the BHH16 framework (https://arxiv.org/pdf/1208.0692v4).

import Mathlib
set_option autoImplicit false
open scoped Matrix.Norms.L2Operator
namespace HKOT23.TraceMoments
end HKOT23.TraceMoments
open HKOT23.TraceMoments

theorem HKOT23.TraceMoments.operator_norm_eigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.IsHermitian) : norm A=‖hA.eigenvalues‖ := by sorry

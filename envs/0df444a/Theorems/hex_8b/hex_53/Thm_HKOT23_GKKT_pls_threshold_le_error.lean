-- Prove2me | Theorems.hex_8b.hex_53.Thm_HKOT23_GKKT_pls_threshold_le_error
-- name    : HKOT23.GKKT.pls_threshold_le_error
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T10:19:22.414195+00:00
-- url     : https://prove2.me/theorems/8b530910-6627-5aa0-bed4-9e97e2ae8358
-- title:
--   The projected least-squares threshold is bounded by the diagonal error
-- statement:
--   Let $I$ be finite, let $\lambda_i,q_i\in\mathbb R$, and let $x,\eta\in\mathbb R$. Assume $q_i\ge0$, $\sum_iq_i=1$, and
--   $$\sum_i\max(0,\lambda_i-x)=1,\qquad \lambda_i-q_i\le\eta\quad(i\in I).$$
--
--   Then $x\le\eta$. This scalar threshold estimate is used in the error analysis of projection onto the density matrices.
-- source:
--   Local Lean source: `Solutions/HKOT23PLSThreshold.lean`, lines 64–92 (module `Solutions.HKOT23PLSThreshold`). Local analytic support for the GKKT20 uniform-measurement and projected least-squares argument used in HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2). The exact formal statement is the local theorem at the cited path.

import Mathlib
set_option autoImplicit false
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem HKOT23.GKKT.pls_threshold_le_error {I : Type*} [Fintype I]
    (eigenvalues diagonal : I → ℝ) (x η : ℝ)
    (hdiag : ∀ i, 0 ≤ diagonal i) (htrace : ∑ i, diagonal i=1)
    (hroot : ∑ i, max 0 (eigenvalues i-x)=1)
    (herror : ∀ i, eigenvalues i-diagonal i ≤ η) : x ≤ η := by sorry

-- Prove2me | Theorems.hex_c0.hex_03.Thm_FourBlockIP_Cor8_hadamard_subdeterminant_bound
-- name    : FourBlockIP.Cor8.hadamard_subdeterminant_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:30:53.306671+00:00
-- url     : https://prove2.me/theorems/c003de6c-32c7-500d-853e-e19611638664
-- title:
--   Hadamard bound for subdeterminants: $|\det A_{R,C}|\le(\sqrt N\,\Delta)^N$
-- statement:
--   Let $A\in\mathbb Z^{m\times N}$ be an integer matrix with all entries bounded by $|A_{ij}|\le\Delta$, and let $A_{R,C}$ be a $k\times k$ submatrix of $A$ with $k\le N$, selected by row indices $r_1,\dots,r_k$ and column indices $c_1,\dots,c_k$. Writing $\Delta'=\max\{\Delta,1\}$,
--
--   $$|\det A_{R,C}|\ \le\ \big(\sqrt N\,\Delta'\big)^{N}.$$
--
--   In the proof of Corollary 8 of Koutecký–Lassota–Ligthart, with $N=p+tn$ the number of variables of the 4-block IP, this is the bound on the maximum absolute subdeterminant of $A$. Multiplied by $N$, it gives the proximity radius $B\le N(\sqrt N\Delta)^N$, within which some optimal integer solution lies around an optimal LP solution.
--
--   **Formalization Note** The row and column selections are arbitrary maps $\mathrm{Fin}\,k\to\mathrm{Fin}\,m$ and $\mathrm{Fin}\,k\to\mathrm{Fin}\,N$, so repeated indices are allowed; the determinant is then $0$ and the bound holds trivially. $\Delta$ is replaced by $\max\{\Delta,1\}$ so that the bound is monotone in the size $k$ (for $\Delta=0$ every nonempty subdeterminant vanishes anyway).
-- source:
--   M. Koutecký, A. Lassota, K. Ligthart, 4-Block IP is in FPT, p. 15, proof of Corollary 8: 'The proximity bound from [CGST86, Theorem 1] ... implies that there exists an optimal solution x* to the 4-block IP satisfying ∥x* − y*∥∞ ≤ B, where B equals the number of variables p+tn times the maximum absolute value of a subdeterminant of A. The Hadamard bound shows that B ≤ (p+tn)·(√(p+tn)·∆)^{p+tn}.'

import Mathlib

open Matrix

namespace FourBlockIP.Cor8

theorem hadamard_subdeterminant_bound {m N k : ℕ} (A : Matrix (Fin m) (Fin N) ℤ) (Δ : ℕ)
    (hA : ∀ i j, |A i j| ≤ (Δ : ℤ)) (r : Fin k → Fin m) (c : Fin k → Fin N) (hk : k ≤ N) :
    |(((A.submatrix r c).det : ℤ) : ℝ)| ≤ (Real.sqrt N * (max Δ 1 : ℕ)) ^ N := by sorry

end FourBlockIP.Cor8

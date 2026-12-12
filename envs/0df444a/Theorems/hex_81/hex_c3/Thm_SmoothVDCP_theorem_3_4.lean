-- Prove2me | Theorems.hex_81.hex_c3.Thm_SmoothVDCP_theorem_3_4
-- name    : SmoothVDCP.theorem_3_4
-- status  : Open
-- author  : @agupte
-- created : 2026-12-12T06:44:34.959182+00:00
-- url     : https://prove2.me/theorems/81c3b443-9dc5-5212-b7dc-d550d81ca797
-- title:
--   Theorem 3.4 — Ivanyos–Santha: diagonal relations over $\mathbb F_p^n$ in time $\mathrm{poly}(\ell,p)$
-- statement:
--   This is the diagonal-equation theorem of Ivanyos and Santha, as used in the paper.
--
--   There is a single deterministic algorithm with the following guarantee. Let $p$ be a prime, $n\ge1$ and $1\le d<p$, and put $g=\gcd(d,p-1)$. Given vectors $\mathbf a_1,\dots,\mathbf a_\ell\in\mathbb F_p^n$ with
--   $$\ell\ \ge\ (n+1)^{g\lceil\log_2(g+1)\rceil}\,g^{\frac{g(g-1)}2\lceil\log_2(g+1)\rceil},$$
--   the algorithm runs in time $\mathrm{poly}(\ell,p)$ and outputs a nonzero $\mathbf u\in\mathbb F_p^\ell$ with
--   $$\sum_{i=1}^{\ell}u_i^{\,d}\,\mathbf a_i=\mathbf 0 .$$
--
--   This is the subroutine that clears the degree-$d$ coefficients of Fourier-sample labels. For $d=1$ it is linear algebra with $\ell=n+1$ vectors.
--
--   **Formalization Note** The algorithm is a polynomial-time Mathlib Turing machine on bit strings. The instance is encoded with $p,n,d,\ell$ in unary and the entries in binary, so polynomial in the input length means $\mathrm{poly}(\ell,p)$. On valid instances the output must be the binary encoding of such a $\mathbf u$; on other inputs it is unconstrained.
-- source:
--   A. Gupte, A Quasipolynomial Quantum Algorithm for the Vector Dihedral Coset Problem with Smooth Modulus, arXiv:2611.18857v1 (13 Nov 2026), https://arxiv.org/abs/2611.18857v1, §3.1, Theorem 3.4, citing G. Ivanyos and M. Santha, Solving systems of diagonal polynomial equations over finite fields, Theoret. Comput. Sci. 657 (2017) 73–85, Section 3 (arXiv:1503.09016)

import Mathlib
import Definitions.hex_a5.hex_0c.Def_SmoothVDCP_Computation

namespace SmoothVDCP

/-- **Theorem 3.4 (Ivanyos–Santha [IS17, Section 3])**, arXiv:2611.18857v1, §3.1. A single
deterministic polynomial-time algorithm, given a prime `p`, `n ≥ 1`, `1 ≤ d < p` and vectors
`a_1, …, a_ℓ ∈ 𝔽_p^n` with `ℓ ≥ (n+1)^{g⌈log₂(g+1)⌉} g^{(g(g-1)/2)⌈log₂(g+1)⌉}`,
`g = gcd(d, p-1)`, outputs a nonzero `u ∈ 𝔽_p^ℓ` with `∑_i u_i^d a_i = 0`. The input lists
`p, n, d, ℓ` in unary, so polynomial time in the input length is `poly(ℓ, p)`. -/
theorem theorem_3_4 :
    ∃ f : List Bool → List Bool, PolyTimeBits f ∧
      ∀ (p : ℕ) [Fact p.Prime] (n d ℓ : ℕ) (a : Fin ℓ → Fin n → ZMod p),
        1 ≤ n → 1 ≤ d → d < p →
        let g := Nat.gcd d (p - 1)
        (n + 1) ^ (g * Nat.clog 2 (g + 1)) * g ^ (g * (g - 1) / 2 * Nat.clog 2 (g + 1)) ≤ ℓ →
        ∃ u : Fin ℓ → ZMod p, f (relationInputBits p n d ℓ a) = vectorBits u ∧ u ≠ 0 ∧
          ∑ i, (u i) ^ d • a i = 0 := by sorry

end SmoothVDCP

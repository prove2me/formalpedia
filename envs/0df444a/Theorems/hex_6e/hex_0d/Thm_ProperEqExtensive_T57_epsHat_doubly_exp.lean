-- Prove2me | Theorems.hex_6e.hex_0d.Thm_ProperEqExtensive_T57_epsHat_doubly_exp
-- name    : ProperEqExtensive.T57.epsHat_doubly_exp
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:57:38.194196+00:00
-- url     : https://prove2.me/theorems/6e0dae81-0f90-55d6-9f0c-f0328c372bf7
-- title:
--   Theorem 4.2's $\hat\varepsilon=\varepsilon^{N+1}/(8N^2d)$ is doubly exponentially small for $N=2^d$
-- statement:
--   Let $d\ge1$ and $0<\varepsilon\le\tfrac12$. Take a tree-form decision problem whose sequence-form polytope has $N=2^d$ pure strategies, so that the parameter of Theorem 4.2 is
--
--   $$\hat\varepsilon=\frac{\varepsilon^{N+1}}{8N^2d}.$$
--
--   Then $\hat\varepsilon$ is doubly exponentially small in $d$:
--
--   $$\hat\varepsilon\ \le\ 2^{-(2^d+1)} .$$
--
--   This quantifies the remark after Theorem 5.7: "this $\hat\varepsilon$ is not small enough to guarantee that $x^*$ is an $\epsilon$-proper equilibrium even for constant $\epsilon$, because Theorem 4.2 would require $\hat\varepsilon$ doubly exponentially smaller than $\epsilon$". By contrast, the $\hat\varepsilon$ of Lemma 5.3 is only singly exponentially small. The algorithm therefore cannot use Theorem 4.2 quantitatively. It relies on the exact limit instead, where sequentially proper and normal-form proper equilibria coincide.
--
--   **Formalization Note** The number of pure strategies is instantiated as $N=2^d$, the hypercube count, matching the doubly-exponential example of Section 3.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), discussion after the proof of Theorem 5.7, p. 16 (PDF p. 18), with the definition of ε̂ in Theorem 4.2, p. 10.

import Mathlib

namespace ProperEqExtensive.T57

theorem epsHat_doubly_exp (d : ℕ) (hd : 1 ≤ d) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ε ^ (2 ^ d + 1) / (8 * ((2 : ℝ) ^ d) ^ 2 * d) ≤ (1 / 2 : ℝ) ^ (2 ^ d + 1) := by sorry

end ProperEqExtensive.T57

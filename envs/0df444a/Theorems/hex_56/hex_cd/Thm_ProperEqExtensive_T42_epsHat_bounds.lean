-- Prove2me | Theorems.hex_56.hex_cd.Thm_ProperEqExtensive_T42_epsHat_bounds
-- name    : ProperEqExtensive.T42.epsHat_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:44:15.986129+00:00
-- url     : https://prove2.me/theorems/56cdbfda-aa19-5748-a98c-b16d52d8b93e
-- title:
--   Side conditions on $\hat\varepsilon=\varepsilon^{N+1}/(8N^2d)$ for $\varepsilon\le1$
-- statement:
--   Let $0<\varepsilon\le1$ and let $N,d\ge1$ be integers; in Theorem 4.2, $N$ is the number of pure sequence-form strategies and $d$ the number of sequences. Put
--
--   $$\hat\varepsilon=\frac{\varepsilon^{N+1}}{8N^2d}.$$
--
--   Then
--
--   1. $\hat\varepsilon\,N\le\varepsilon$;
--   2. $\hat\varepsilon<1/N^2$;
--   3. $\hat\varepsilon\le 1/(2N^2d)$.
--
--   These are the side conditions used in the proof of Theorem 4.2. Condition 1 is used in clause (1), and conditions 2 and 3 in Lemmas 4.3 and 4.5. They hold whenever $\varepsilon\le1$, which is why the mission states Theorem 4.2 for $\varepsilon\le1$ rather than for all $\varepsilon>0$.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Theorem 4.2 and its proof (Lemmas 4.3, 4.5, 4.6), pp. 10-12; corrections recorded in the mission discussion.

import Mathlib

namespace ProperEqExtensive.T42

theorem epsHat_bounds (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) : ε ^ (N + 1) / (8 * (N : ℝ) ^ 2 * d) * N ≤ ε ∧ ε ^ (N + 1) / (8 * (N : ℝ) ^ 2 * d) < 1 / (N : ℝ) ^ 2 ∧ ε ^ (N + 1) / (8 * (N : ℝ) ^ 2 * d) ≤ 1 / (2 * (N : ℝ) ^ 2 * d) := by sorry

end ProperEqExtensive.T42

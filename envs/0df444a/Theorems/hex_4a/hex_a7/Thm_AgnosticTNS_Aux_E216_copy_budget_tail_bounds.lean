-- Prove2me | Theorems.hex_4a.hex_a7.Thm_AgnosticTNS_Aux_E216_copy_budget_tail_bounds
-- name    : AgnosticTNS.Aux.E216.copy_budget_tail_bounds
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:18:07.431108+00:00
-- url     : https://prove2.me/theorems/4aa752b9-d85c-5264-8de3-405800dca2f4
-- title:
--   Copy budget (2.14) gives failure probabilities $\le\delta/3$ in (2.16)–(2.17) (Corollary 2.7)
-- statement:
--   This is the parameter arithmetic in the proof of Corollary 2.7 of Caro–McHugh–Strelchuk (subnormalised tomography from bounds on the success probability). It shows that the copy budget (2.14) makes both failure probabilities (2.16) and (2.17) at most $\delta/3$.
--
--   Let $N\ge0$ be the number of successful copies required, let $0<\mu_\ell\le\mu$ (the lower bound on the success probability and its true value), $\eta>0$ and $0<\delta<1$. Suppose the budget satisfies
--   $$
--   m_B\ \ge\ \frac{2N}{\mu_\ell}+\frac8{\mu_\ell}\log\frac3\delta+\frac2{\eta^2}\log\frac6\delta .\qquad(2.14)
--   $$
--   Then:
--
--   1. $m_B\mu\ge2N+8\log(3/\delta)$;
--   2. $\exp(-m_B\mu/8)\le\delta/3$, which is the Chernoff bound (2.16) on $\Pr[M<N]$;
--   3. $2\exp(-m_B\eta^2/2)\le\delta/3$, which is the Hoeffding bound (2.17) on $\Pr[|\hat\mu-\mu|>\eta/2]$.
--
--   **Formalization Note** The budget is stated as a real lower bound (the paper takes its ceiling); the probabilistic inequalities themselves are standard and not part of this statement.
-- source:
--   Caro–McHugh–Strelchuk, Efficient Agnostic Learning of Tensor Network States (STOC 2027 submission #1106), Corollary 2.7 and its proof, Eqs. (2.14), (2.16), (2.17), p.15

import Mathlib

namespace AgnosticTNS.Aux.E216

theorem copy_budget_tail_bounds (N mB μl μ η δ : ℝ) (hN : 0 ≤ N) (hμl : 0 < μl) (hμ : μl ≤ μ) (hη : 0 < η)
    (hδ : 0 < δ) (hδ1 : δ < 1)
    (hm : 2 * N / μl + 8 / μl * Real.log (3 / δ) + 2 / η ^ 2 * Real.log (6 / δ) ≤ mB) :
    2 * N + 8 * Real.log (3 / δ) ≤ mB * μ ∧
      Real.exp (-(mB * μ) / 8) ≤ δ / 3 ∧
      2 * Real.exp (-(mB * η ^ 2) / 2) ≤ δ / 3 := by sorry

end AgnosticTNS.Aux.E216

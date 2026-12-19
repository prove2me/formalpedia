-- Prove2me | Theorems.hex_62.hex_62.Thm_LaborFisherCE_theorem_8
-- name    : LaborFisherCE.theorem_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:32.621406+00:00
-- url     : https://prove2.me/theorems/6262917c-4472-5fa9-9afc-38820921c398
-- title:
--   Theorem 8 — with equal budgets and equal earning requirements every CE is envy-free, and proportional under concavity (corrected: max for arg max)
-- statement:
--   Let a labor market with general utilities $u_i$ and disutilities $d_j$ satisfy the standing assumptions, with $B_1=\dots=B_n$ and $E_1=\dots=E_m$.
--   * **Envy-freeness** (for any utility and disutility functions): every competitive equilibrium $(p,x,y)$ has $u_i(x_i)=\max_{i'}u_i(x_{i'})$ for every user and $d_j(y_j)=\min_{j'}d_j(y_{j'})$ for every worker.
--   * **Proportionality**: if moreover every $u_i$ is concave and every $d_j$ convex on $\mathbb R^k_+$, with $u_i(0)=d_j(0)=0$, then every competitive equilibrium has $u_i(x_i)\ge\frac1n u_i(\sum_jy_j)$ and $d_j(y_j)\le\frac1m d_j(\sum_ix_i)$.
--
--   Differences from the source:
--   - correction: u_i(x_i) = arg max_{i′} u_i(x_i′), d_j(y_j) = arg min_{j′} d_j(y_j′) → u_i(x_i′) ≤ u_i(x_i) and d_j(y_j) ≤ d_j(y_j′) for all i′, j′ (i.e. = max, = min); reason: a value cannot equal a set of indices; the proof ('x_i ∈ D*_i(p)') shows the value equality u_i(x_i) = max_{i′} u_i(x_i′), the standard envy-freeness (PDF 23). Excluded cases: none
--   - encoding: u_i concave, d_j convex → ConcaveOn ℝ (orthant k) (u i), ConvexOn ℝ (orthant k) (d j); reason: the agents' domain ℝ^k_+
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Theorem 8, p. 23

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market

/-!
# Theorem 8 — with equal endowments every competitive equilibrium is envy-free, and proportional
# under concavity

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Theorem 8, p. 23.

**Formalization Note.**
* The printed envy-freeness "`u_i(x_i) = arg max_{i'} u_i(x_{i'})`" equates a value with a set of
  indices; the intended (and proved) statement is `u_i(x_i) = max_{i'} u_i(x_{i'})`, i.e.
  `u_i(x_{i'}) ≤ u_i(x_i)` for all `i'` (the maximum is attained at `i' = i`); likewise
  `d_j(y_j) = min_{j'} d_j(y_{j'})`.
* Envy-freeness holds "for any utility function": no hypothesis on `u`, `d` beyond equal budgets
  `B_1 = ⋯ = B_n` and equal earning requirements `E_1 = ⋯ = E_m`.
* Proportionality assumes `u_i` concave, `d_j` convex (on `ℝ^k_+`) and `u_i(0) = d_j(0) = 0`.
* Hypotheses also include the standing assumptions (`n, m, k ≥ 1`, `B_i, E_j > 0`,
  `Σ B = Σ E`; pp. 8–9). `1/n`, `1/m` are real divisions with `n, m ≥ 1`.
-/

namespace LaborFisherCE

open Finset

/-- **Theorem 8** (arXiv:2606.15060v1, p. 23): with equal budgets and equal earning
requirements, every competitive equilibrium allocation is envy-free; if moreover the utilities
are concave, the disutilities convex and all vanish at `0`, it is proportional:
`u_i(x_i) ≥ (1/n) u_i(Σ_j y_j)` and `d_j(y_j) ≤ (1/m) d_j(Σ_i x_i)`. -/
theorem theorem_8 {n m k : ℕ} (M : Market n m k) (hM : M.Standing)
    (hB : ∀ i i', M.B i = M.B i') (hE : ∀ j j', M.E j = M.E j') :
    (∀ p x y, M.IsCE p x y →
        (∀ i i', M.u i (x i') ≤ M.u i (x i)) ∧ ∀ j j', M.d j (y j) ≤ M.d j (y j')) ∧
    ((∀ i, ConcaveOn ℝ (orthant k) (M.u i)) → (∀ j, ConvexOn ℝ (orthant k) (M.d j)) →
      (∀ i, M.u i 0 = 0) → (∀ j, M.d j 0 = 0) →
      ∀ p x y, M.IsCE p x y →
        (∀ i, (1 / (n : ℝ)) * M.u i (∑ j, y j) ≤ M.u i (x i)) ∧
          ∀ j, M.d j (y j) ≤ (1 / (m : ℝ)) * M.d j (∑ i, x i)) := by sorry

end LaborFisherCE

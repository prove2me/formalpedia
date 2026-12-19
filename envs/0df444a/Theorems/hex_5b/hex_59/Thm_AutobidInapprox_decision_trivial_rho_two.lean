-- Prove2me | Theorems.hex_5b.hex_59.Thm_AutobidInapprox_decision_trivial_rho_two
-- name    : AutobidInapprox.decision_trivial_rho_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:27:14.828246+00:00
-- url     : https://prove2.me/theorems/5b59f1ae-ee2e-59d2-a502-919d041562d6
-- title:
--   The equilibrium-welfare decision problem is trivial for $\rho\ge2$
-- statement:
--   On p. 10 the paper introduces "a decision version of this problem, where the question is whether there exists an autobidding equilibrium whose welfare is within a certain factor $\rho\ge1$ from the optimal $\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)$", and remarks that "in view of Proposition 2.4, this question is trivial when $\rho\ge2$, so the interesting regime is when $\rho<2$."
--
--   This lemma makes the remark precise. Consider an autobidding instance with a nonempty finite set of autobidders, nonnegative values $v_{ij}\ge0$, and no reserve prices or signals, and let $\rho\ge2$. If the instance has an autobidding equilibrium, as Proposition 2.4 guarantees, then it has one, $(\boldsymbol m,\boldsymbol x)$, with
--
--   $$\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)\ \le\ \rho\cdot\mathrm{LWel}(\boldsymbol x),$$
--
--   where the supremum ranges over all allocations. In fact every equilibrium qualifies, by [Proposition 2.6](p2m:theorem/a86e6a68-4e43-5a88-9d7a-4f9b092951fd) together with $\mathrm{LWel}(\boldsymbol x)\ge0$. So for $\rho\ge2$ the decision problem always has answer *yes*. This is why the hardness results of Section 3 (Corollary 3.15) concern factors $\rho<2$.
--
--   **Formalization Note** Existence of an equilibrium (Proposition 2.4, a fixed-point theorem) is taken as a hypothesis.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, p. 10 (paragraph after Remark 2.7): 'In view of Proposition 2.4, this question is trivial when rho >= 2, so the interesting regime is when rho < 2'

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
noncomputable section
open Classical

namespace AutobidInapprox
/-- **The decision version is trivial for `ρ ≥ 2`** (arXiv:2602.09110v1, p. 10: "whether there exists
an autobidding equilibrium whose welfare is within a certain factor `ρ ≥ 1` from the optimal
`sup LWel(x*)`. In view of Proposition 2.4, this question is trivial when `ρ ≥ 2`"). On a plain
instance with at least one autobidder and nonnegative values, if an autobidding equilibrium exists
(Proposition 2.4) and `ρ ≥ 2`, then every equilibrium `(m, x)` satisfies
`sup_{x*} LWel(x*) ≤ ρ · LWel(x)`, so the answer is always yes. -/
theorem decision_trivial_rho_two {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve) (ρ : ℝ) (hρ : 2 ≤ ρ)
    (hex : ∃ m x, I.IsEquilibrium m x) :
    ∃ m x, I.IsEquilibrium m x ∧ I.optAllocWelfare ≤ ρ * I.welfare x := by
  sorry
end AutobidInapprox

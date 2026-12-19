-- Prove2me | Theorems.hex_6a.hex_0a.Thm_AutobidInapprox_any_equilibrium_two_approx
-- name    : AutobidInapprox.any_equilibrium_two_approx
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T16:33:35.658194+00:00
-- url     : https://prove2.me/theorems/6a0a12a6-a450-57fc-bbd2-cac2f44c0d59
-- title:
--   Any autobidding equilibrium is a $2$-approximation of the best one
-- statement:
--   This is the remark after Proposition 2.6 (p. 9): for $\rho=2$, the approximation problem (3) "reduces to finding any autobidding equilibrium; (3) would then automatically be met since $\mathrm{OPT}\le\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)$."
--
--   Consider an autobidding instance with a nonempty finite set of autobidders, nonnegative values, and no reserve prices or signals. Let $(\boldsymbol m,\boldsymbol x)$ and $(\boldsymbol m',\boldsymbol x')$ be autobidding equilibria. Then:
--
--   1. the equilibrium allocation $\boldsymbol x'$ is an allocation, so $\mathrm{LWel}(\boldsymbol x')\le\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*)$;
--
--   2. combined with [Proposition 2.6](p2m:theorem/a86e6a68-4e43-5a88-9d7a-4f9b092951fd),
--   $$\mathrm{LWel}(\boldsymbol x')\ \le\ 2\,\mathrm{LWel}(\boldsymbol x).$$
--
--   Taking the supremum over equilibria $(\boldsymbol m',\boldsymbol x')$, every equilibrium $(\boldsymbol m,\boldsymbol x)$ satisfies (3), $\mathrm{LWel}(\boldsymbol x)\ge\frac12\,\mathrm{OPT}$, where $\mathrm{OPT}$ is the optimal welfare over equilibria. Approximating the best equilibrium within $\rho=2$ is therefore as easy as finding any equilibrium. The paper's hardness results concern $\rho<2$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, p. 9 (after Proposition 2.6 and (3): 'Proposition 2.6 implies that for rho = 2, this reduces to finding any autobidding equilibrium; (3) would then automatically be met since OPT <= sup LWel(x*)')

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives

noncomputable section
open Classical

namespace AutobidInapprox

/-- **Any equilibrium is a `2`-approximation** (arXiv:2602.09110v1, p. 9, after Proposition 2.6:
"for `ρ = 2`, this reduces to finding any autobidding equilibrium; (3) would then automatically be
met since `OPT ≤ sup_{x*} LWel(x*)`"). On an instance with nonnegative values, no reserve prices or
signals, and at least one autobidder, every equilibrium allocation is an allocation, so its welfare is
at most the optimal welfare; combined with Proposition 2.6, any equilibrium `(m, x)` satisfies
`LWel(x') ≤ 2 LWel(x)` for every equilibrium `(m', x')`, i.e. (3) holds with `ρ = 2`. -/
theorem any_equilibrium_two_approx {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (hNR : I.NoReserve)
    (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (m' : N → ℝ) (x' : N → S → ℝ) (heq' : I.IsEquilibrium m' x') :
    I.welfare x' ≤ I.optAllocWelfare ∧ I.welfare x' ≤ 2 * I.welfare x := by
  sorry

end AutobidInapprox

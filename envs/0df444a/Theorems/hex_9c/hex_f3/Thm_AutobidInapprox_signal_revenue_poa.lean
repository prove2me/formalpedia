-- Prove2me | Theorems.hex_9c.hex_f3.Thm_AutobidInapprox_signal_revenue_poa
-- name    : AutobidInapprox.signal_revenue_poa
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T17:54:56.032095+00:00
-- url     : https://prove2.me/theorems/9cf324d7-c35a-5dce-941d-ec7923101bbf
-- title:
--   Revenue price of anarchy $1/\gamma$ under reserve prices set to $\gamma$-approximate signals
-- statement:
--   After Theorem 3.17 (p. 17) the paper remarks: "This again approaches the PoA bound (with respect to revenue) of $1/\gamma$ established by Balseiro et al. [2021]." This lemma proves that bound in the paper's model.
--
--   Let $I$ be an autobidding instance with a nonempty finite set of autobidders and nonnegative values. Each autobidder faces its $\gamma$-approximate signal $\mathrm{sig}_{ij}\in[\gamma v_{ij},v_{ij}]$ as a reserve price (Definition 3.16), with $0\le\gamma\le1$. Let $(\boldsymbol m,\boldsymbol x)$ be an autobidding equilibrium in which every item is fully allocated. Then:
--
--   1. its revenue is at least a $\gamma$ fraction of the optimal welfare:
--   $$\mathrm{Revenue}(\boldsymbol m,\boldsymbol x)\ \ge\ \gamma\cdot\sup_{\boldsymbol x^*}\mathrm{LWel}(\boldsymbol x^*);$$
--   2. for every other autobidding equilibrium $(\boldsymbol m',\boldsymbol x')$ with every item fully allocated,
--   $$\gamma\cdot\mathrm{Revenue}(\boldsymbol m',\boldsymbol x')\ \le\ \mathrm{Revenue}(\boldsymbol m,\boldsymbol x).$$
--
--   So the revenue price of anarchy is at most $1/\gamma$. Theorem 3.17 shows that approximating the revenue-optimal equilibrium within $1/(\gamma+\epsilon)$ is NP-hard, which nearly matches this bound.
--
--   **Formalization Note** Revenue is the total payment $\sum_{i,j}x_{ij}p_{ij}$. Full allocation is assumed for the reason explained in [signal_unsold_equilibrium](p2m:theorem/039f3ace-925f-5b68-9309-b593c3ce2f4a).
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, Section 3.4, p. 17 (after Theorem 3.17): 'This again approaches the PoA bound (with respect to revenue) of 1/gamma established by Balseiro et al. [2021]'

import Mathlib
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_04.hex_06.Def_AutobidInapprox_Signals
noncomputable section
open Classical

namespace AutobidInapprox
/-- **Revenue price of anarchy `1/γ` under reserve prices set to γ-approximate signals** (Balseiro et
al. 2021, as recalled in arXiv:2602.09110v1, Section 3.4, p. 17: Theorem 3.17 "approaches the PoA
bound (with respect to revenue) of `1/γ` established by Balseiro et al. [2021]"). At an autobidding
equilibrium `(m, x)` with γ-approximate signals (`0 ≤ γ ≤ 1`), nonnegative values and every item
fully allocated, the revenue is at least `γ · sup LWel(x*)`; consequently it is at least `γ` times
the revenue of any other autobidding equilibrium `(m', x')`. -/
theorem signal_revenue_poa {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hsig : I.GammaSignals γ) (m : N → ℝ) (x : N → S → ℝ) (heq : I.IsEquilibrium m x)
    (hfull : ∀ j, ∑ i, x i j = 1) :
    γ * I.optAllocWelfare ≤ I.revenue m x ∧
      ∀ m' x', I.IsEquilibrium m' x' → (∀ j, ∑ i, x' i j = 1) →
        γ * I.revenue m' x' ≤ I.revenue m x := by
  sorry
end AutobidInapprox

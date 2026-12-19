-- Prove2me | Theorems.hex_9b.hex_69.Thm_AutobidInapprox_approx_revenue_le_welfare
-- name    : AutobidInapprox.approx_revenue_le_welfare
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:44:53.915053+00:00
-- url     : https://prove2.me/theorems/9b699dd6-ba2a-5752-9c3a-b730eff7c0a4
-- title:
--   Approximate equilibria: $0\le(1-\beta)\,\mathrm{Rev}\le\mathrm{LWel}$
-- statement:
--   This is the revenue step of the proof of Proposition 2.6 (Section A.1), "the last inequality follows from the RoS constraints", for the $\beta$-approximate equilibria of Definition 2.5.
--
--   Let $I$ be an autobidding instance without reserve prices or signals, let $\beta\in\mathbb R$, and let $(\boldsymbol m,\boldsymbol x)$ be a $\beta$-approximate autobidding equilibrium of $I$. Write
--   $$\mathrm{Rev}(\boldsymbol m,\boldsymbol x)=\sum_{i}\sum_j x_{ij}p_{ij},\qquad p_{ij}=\max_{i'\ne i}m_{i'}v_{i'j},$$
--   for the second-price revenue. Then
--   $$0\ \le\ \mathrm{Rev}(\boldsymbol m,\boldsymbol x)\qquad\text{and}\qquad(1-\beta)\,\mathrm{Rev}(\boldsymbol m,\boldsymbol x)\ \le\ \mathrm{LWel}(\boldsymbol x).$$
--
--   For exact equilibria ($\beta=0$) this is the familiar fact that revenue never exceeds liquid welfare. It is the ingredient that turns the per-item bound $\mathrm{OPT}\le\mathrm{LWel}+\mathrm{Rev}$ into the price-of-anarchy bound.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Proposition 2.6 in Section A.1 (p. 26, last inequality 'follows from the RoS constraints'), for Definition 2.5 (p. 9)

import Mathlib
import Definitions.hex_a1.hex_49.Def_AutobidInapprox_Model
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Definitions.hex_93.hex_c4.Def_AutobidInapprox_ApproxEquilibrium

namespace AutobidInapprox

/-- **Revenue versus welfare in approximate equilibria** (the last step of the proof of
Proposition 2.6, Section A.1 of arXiv:2602.09110v1, for Definition 2.5). In a `β`-approximate
autobidding equilibrium the second-price revenue `Σ_i Σ_j x_{ij} p_{ij}` is nonnegative and
`(1 − β)` times it is at most the welfare. On an instance without reserve prices this revenue is
`I.revenue m x`. -/
theorem approx_revenue_le_welfare {N S : Type} [Fintype N] [Fintype S] (I : Instance N S)
    (hNR : I.NoReserve) (β : ℝ) (m : N → ℝ) (x : N → S → ℝ)
    (heq : I.IsApproxEquilibrium β m x) :
    0 ≤ I.revenue m x ∧ (1 - β) * I.revenue m x ≤ I.welfare x := by sorry

end AutobidInapprox

-- Prove2me | Theorems.hex_4c.hex_70.Thm_BKMultiUnit_asymptotic_threshold_suffices
-- name    : BKMultiUnit.asymptotic_threshold_suffices
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:18:25.485492+00:00
-- url     : https://prove2.me/theorems/4c708b62-6900-5ea8-b611-ca0759faa23c
-- title:
--   A uniform test-price criterion for large-market competition
-- statement:
--   Suppose supply, available units and additional bidders divided by $n$ tend to $\sigma,\alpha,x$, respectively, with feasible supply eventually between $\Gamma m$ and $m\le n$. Write $q=\sigma/(1+x)$. Choose a price $z>0$ with $\sigma z>\Gamma$ and two cutoffs $p_0,b>q$. Suppose each admissible extremal distribution either has endpoint atom at least $p_0$ or has probability at least $b$ of reaching $z$. Assume either $\Gamma\alpha<\sigma$ or $\sigma<\min(\alpha,p_0)$. Then for all sufficiently large markets,
--   $$
--   \forall F\in\mathcal F_{\lambda\text{-Reg}},\quad \Gamma\,\mathrm{RevOPT}_{m:n}(F)\le\mathrm{RevVCG}_{s:n+k}(F).
--   $$
--   The conclusion is uniform over distributions and also covers the tight supply choice $s=\lceil\Gamma m\rceil$.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Appendix E.3, proof of Theorem 5.2, pp. 51–53, cases (i.a)–(i.c) and (ii); proof of Theorem 4.2, Appendix E.1. Uniform form of the order-statistic argument.

import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_03.hex_d3.Def_BKMultiUnit_revOPT
import Definitions.hex_8d.hex_57.Def_BKMultiUnit_lambdaRegClass
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_04.hex_87.Def_BKMultiUnit_truncGP

open MeasureTheory Set Filter
open scoped Topology ENNReal

theorem BKMultiUnit.asymptotic_threshold_suffices (l : ℝ) (hl : l ∈ Icc (0:ℝ) 1) {α σ Γ x p₀ b z : ℝ} (hΓ : Γ ∈ Ioc (0:ℝ) 1)
    (hσ : 0 < σ) (hx : 0 ≤ x) (hp₁ : p₀ ≤ 1) (hp₀ : σ/(1+x) < p₀)
    (hroom : Γ*α < σ ∨ (σ < α ∧ σ < p₀)) (hb : σ/(1+x) < b)
    (hz : 0 < z) (hz' : Γ < σ*z) (m s k : ℕ → ℕ)
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 α))
    (hs : Tendsto (fun n : ℕ => (s n:ℝ)/n) atTop (𝓝 σ))
    (hk : Tendsto (fun n : ℕ => (k n:ℝ)/n) atTop (𝓝 x))
    (hn : ∀ᶠ n in atTop, s n ≤ m n ∧ m n ≤ n ∧ Γ*(m n:ℝ) ≤ s n)
    (hfamily : ∀ a : ℝ, 1 ≤ a → (l = 0 → a ≤ Real.exp 1) → (0 < l → l < 1 → a ≤ (1-l)^(-1/l)) →
      p₀ ≤ 1/a ∨ b ≤ (if l=0 then truncExp a else truncGP l a).real (Ici z)) :
    ∀ᶠ n in atTop, ∀ μ ∈ lambdaRegClass l, ENNReal.ofReal Γ * revOPT (m n) n μ ≤ revVCG (s n) (n+k n) μ := by sorry

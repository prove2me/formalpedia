-- Prove2me | Theorems.hex_51.hex_f4.Thm_BKMultiUnit_endpoint_high_supply_guarantee
-- name    : BKMultiUnit.endpoint_high_supply_guarantee
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:13:59.722318+00:00
-- url     : https://prove2.me/theorems/51f4fffa-9076-5cce-b9f2-cfc0f440d736
-- title:
--   Uniform supply-limiting guarantee when the endpoint atom exceeds the supply ratio
-- statement:
--   Suppose $m_n/n\to\alpha$ and $s_n/n\to\sigma$ with $0<\sigma<\alpha$, and eventually $\Gamma m_n\le s_n$, $m_n\le n$. Fix $p_0>\sigma$ with $p_0\le1$. Then, eventually, for every $p\in[p_0,1]$ and $K\sim\mathrm{Bin}(n,p)$,
--   $$
--   \Gamma\,\mathbb E[\min(m_n,K)]\le s_n\Pr(K>s_n).
--   $$
--   For a truncated law with mass $p$ at the reserve, charging the endpoint whenever more than $s_n$ bidders reach it suffices for the target. The estimate applies even when the supply is exactly $\Gamma m_n$.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, https://arxiv.org/pdf/2602.11959v1, Appendix E.3, proof of Theorem 5.2, cases (i.a), (i.b) and (ii), pp. 52–53. Uniform finite-market estimate supporting the stated supply choice.

import Definitions.hex_7d.hex_c6.Def_matrix_completion_fixed_cardinality

open MatrixCompletion Finset Set Filter
open scoped Topology

theorem BKMultiUnit.endpoint_high_supply_guarantee {α σ p₀ Γ : ℝ} (hσ : 0 < σ) (hσα : σ < α) (hp₀ : σ < p₀) (hp₁ : p₀ ≤ 1)
    (hΓ : 0 ≤ Γ) (m s : ℕ → ℕ)
    (hm : Tendsto (fun n : ℕ => (m n:ℝ)/n) atTop (𝓝 α))
    (hs : Tendsto (fun n : ℕ => (s n:ℝ)/n) atTop (𝓝 σ))
    (hn : ∀ᶠ n in atTop, m n ≤ n ∧ Γ*(m n:ℝ) ≤ s n) :
    ∀ᶠ n in atTop, ∀ p ∈ Icc p₀ 1,
      Γ*(∑ j ∈ range (n+1), (min (m n) j:ℕ)*binomialCardinalityProb n j p) ≤
        (s n:ℝ)*(1-binomialLowerTailProb n (s n) p) := by sorry

-- Prove2me | Theorems.hex_70.hex_8e.Thm_OrderTrotter_fact_5
-- name    : OrderTrotter.fact_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:25.199036+00:00
-- url     : https://prove2.me/theorems/708ec2e1-e21d-5eed-a9c9-c25112b2b4d4
-- title:
--   Fact 5: under a depth-$d$ restriction the wave-like $2(d-1)$-periodic patterns minimize the asymptotic mean per-term bound ($p\in\{2,4\}$, $d\ge2$)
-- statement:
--   For $p\in\{2,4\}$ and every integer $d\ge2$: among ordering patterns $c\in\{0,1\}^{N+p-1}$ whose single stage has depth at most $d$ (by Lemma 8: no constant run longer than $d-1$), the minimum of the mean per-term bound $\frac1N\sum_{j=1}^N|f_p(c_j,\dots,c_{j+p-1})|$ converges as $N\to\infty$, and its limit equals the limit of the same mean for the wave-like $2(d-1)$-translation-invariant pattern $c=1^{d-1}0^{d-1}1^{d-1}\cdots$ and for $c=0^{d-1}1^{d-1}0^{d-1}\cdots$. Multiplying by $\tau^{p+1}E_{H,p}\ge0$ gives the statement for the bound (A7).
--
--   Differences from the source:
--   - reading: 'a depth-d permutation minimizing this mean per-term bound is the wave-like permutation' → the limit of the minimum over patterns of depth ≤ d exists and equals the limits for both wave patterns; reason: the wave patterns have depth exactly d, so the ≤ d statement also covers 'depth d'; 'minimizing the asymptotic mean' is read as in Theorem 2
--   - generalization: the per-term bound (A7) = (1/N)τ^{p+1}E_{H,p}Σ|f_p| → the h-independent mean (1/N)Σ|f_p|; reason: (A7) is this mean times the constant τ^{p+1}E_{H,p} ≥ 0, so the statement for every h and τ follows
--   - encoding: f_p(c′) := β_{p,c,j}, the coefficient of [H_j,[…,[H_{j+p−1},H_{j+p}]]] in Ã^ND_{p,c} / (−(−i)^{p+1}τ^{p+1}) (A4) → fP p c′: the coefficient of the word X_1⋯X_{p+1} in the τ^{p+1} part of e^{−iτΣX} − S^(p)_{c′}(τ) over noncommuting X, divided by −(−i)^{p+1}, computed in the path representation Y_i = E_{i−1,i} ∈ Mat_{p+2}(ℝ); reason: the matrix coefficient β is not determined when the canonical commutator vanishes; the formal coefficient is the paper's β whenever it is determined and reproduces Facts 1 and 3
-- source:
--   Liu, Wei, Foss-Feig, Gorshkov and Childs, arXiv:2610.03672v1, Fact 5, p. 24

import Mathlib
import Definitions.hex_5c.hex_74.Def_OrderTrotter_Depth
import Definitions.hex_a4.hex_c8.Def_OrderTrotter_Coefficient

set_option autoImplicit false

open Filter Topology

namespace OrderTrotter

/-- Fact 5 (arXiv:2610.03672v1, Appendix A, p. 24). For `p ∈ {2, 4}` and every `d ≥ 2`, among
ordering patterns of single-stage depth at most `d` (Lemma 8: `1 + longest constant run ≤ d`),
the `2(d−1)`-translation-invariant wave-like patterns `c = 1^{d−1}0^{d−1}1^{d−1}…` and
`c = 0^{d−1}1^{d−1}0^{d−1}…` minimize the asymptotic mean per-term bound: the limit as
`N → ∞` of the minimum over depth-`≤ d` patterns `c ∈ {0,1}^{N+p−1}` of
`(1/N) ∑_{j=1}^{N} |f_p(c_j, …, c_{j+p−1})|` exists and equals the limit of the same mean for
each wave pattern. (The bound (A7) is this mean times the constant `τ^{p+1} E_{H,p} ≥ 0`.) -/
theorem fact_5 (p : ℕ) (hp : p = 2 ∨ p = 4) (d : ℕ) (hd : 2 ≤ d) :
    ∃ ℓ : ℝ, Tendsto (fun N : ℕ => minMeanAbsFDepth p d N) atTop (𝓝 ℓ) ∧
      Tendsto (fun N : ℕ => meanAbsF p N (wave d true)) atTop (𝓝 ℓ) ∧
      Tendsto (fun N : ℕ => meanAbsF p N (wave d false)) atTop (𝓝 ℓ) := by sorry

end OrderTrotter

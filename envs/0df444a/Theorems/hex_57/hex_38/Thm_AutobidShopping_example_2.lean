-- Prove2me | Theorems.hex_57.hex_38.Thm_AutobidShopping_example_2
-- name    : AutobidShopping.example_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:56.212903+00:00
-- url     : https://prove2.me/theorems/5738dbc8-c86e-55bf-a5f7-13f248404829
-- title:
--   Example 2 — a tight instance for the PoA bound, for GSP and VCG
-- statement:
--   For every $K\ge1$ and $0<\varepsilon\le1$: two bidders, $K$ slots with $c_k=1$; bidder 1 has $K$ items with $v_{11}=K$, $v_{1j}=\varepsilon$ ($j\ge2$), bidder 2 has $K$ items with $v_{2j}=1$. With $\alpha=(1/\varepsilon,1)$ the bids are $b_{11}=K/\varepsilon$, $b_{1j}=1$ ($j>1$), $b_{2j}=1$. With ties broken in favour of bidder 1 ($\pi$ the point mass on the ranking $(1,1),\dots,(1,K),(2,1),\dots,(2,K)$) bidder 1 wins all $K$ slots, $V_1=K+(K-1)\varepsilon$, $V_2=0$, and under GSP and under VCG $P_1=K$, $P_2=0$; $(\alpha,\pi)$ is an autobidding equilibrium with cap $A=1/\varepsilon$, $\mathrm{Wel}(\pi)=K+(K-1)\varepsilon$ and $\mathrm{Wel}_{opt}=2K-1$, so $\mathrm{Wel}_{opt}/\mathrm{Wel}(\pi)=\frac{2K-1}{K+(K-1)\varepsilon}$. Moreover $\lim_{K\to\infty}\lim_{\varepsilon\to0}\frac{2K-1}{K+(K-1)\varepsilon}=\lim_{K\to\infty}\frac{2K-1}{K}=2$: for every $K\ge1$ the ratio tends to $(2K-1)/K$ as $\varepsilon\to0^+$, and $(2K-1)/K\to2$.
--
--   Differences from the source:
--   - encoding: bidders [n], items [m], ranks 1..nm; Ω = the permutations of the nm items; π a probability distribution over Ω → 0-based Fin n, Fin m and ranks Fin (n*m); Alloc n m = Fin (n*m) ≃ Fin n × Fin m; π : Alloc n m → ℝ with π ≥ 0 and Σ π = 1; reason: Lean convention; the same objects (Ω is finite, so a distribution is a nonnegative weight function summing to 1)
--   - reading: ε > 0 'a small constant'; the cap A of Definition 1 not specified → every 0 < ε ≤ 1, with cap A = 1/ε; every K ≥ 1; reason: α_1 = 1/ε ∈ [1, A] needs ε ≤ 1 and A ≥ 1/ε; for K ≥ 2 bidder 1's ROI constraint is slack, so condition (c) forces α_1 = A, i.e. A = 1/ε; v_11 ≥ v_1j and Wel_opt = 2K − 1 also need ε ≤ 1
--   - reading: ties broken in favour of bidder 1 → π = the point mass on canonAlloc 2 K: (1,1), …, (1,K), (2,1), …, (2,K); reason: the order inside each bidder's tied items is not specified; every such order gives the same values and payments
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Example 2, pp. 14–15

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
import Definitions.hex_cf.hex_53.Def_AutobidShopping_Equilibrium

namespace AutobidShopping

/-- **Example 2** (Tightness of the PoA Bound) (reading: cap `A = 1/ε`, `0 < ε ≤ 1`)
(Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping,
arXiv:2602.21966v2, Example 2, pp. 14–15). Two bidders and `K` slots with unit click-through
rates. Bidder 1 has `K` items with values `v_11 = K`, `v_1j = ε` (`j ≥ 2`); bidder 2 has `K`
items with values `v_2j = 1`. With multipliers `α_1 = 1/ε`, `α_2 = 1` the bids are `b_11 = K/ε`,
`b_1j = 1` (`j > 1`), `b_2j = 1`; with ties broken in favour of bidder 1, bidder 1 wins all `K`
slots. Under GSP or VCG, `V_1 = K + (K − 1)ε ≥ K = P_1`, bidder 2 has value and payment `0`, and
this is an autobidding equilibrium with `Wel(π) = K + (K − 1)ε`, while `Wel_opt = 2K − 1`. The
ratio is `Wel_opt / Wel(π) = (2K − 1)/(K + (K − 1)ε)`, and
`lim_{K→∞} lim_{ε→0} (2K − 1)/(K + (K − 1)ε) = lim_{K→∞} (2K − 1)/K = 2`.

**Formalization Note.** Bidders are indices `0` (bidder 1) and `1` (bidder 2), each with `m = K`
items; `π` is the point mass on the ranking `(0,0), (0,1), …, (0,K−1), (1,0), …, (1,K−1)`
(`canonAlloc 2 K`), which is the paper's "ties broken in favour of bidder 1". For `K ≥ 2`
bidder 1's ROI constraint is slack, so condition (c) of Definition 1 forces `α_1 = A`: the cap is
`A = 1/ε`, which the paper leaves implicit. `Wel_opt = 2K − 1` and `v_11 ≥ v_1j` need `ε ≤ 1`
(the paper's "small constant"). Stated for every `K ≥ 1` and `0 < ε ≤ 1`, for both payment
rules. The iterated limit is stated as its two steps: for every `K ≥ 1` the ratio tends to
`(2K − 1)/K` as `ε → 0⁺`, and `(2K − 1)/K → 2` as `K → ∞`. -/
theorem example_2 (K : ℕ) (hK : 1 ≤ K) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let v : Item 2 K → ℝ := fun x => if x.1 = 0 then (if (x.2 : ℕ) = 0 then (K : ℝ) else ε) else 1
    let c : Fin K → ℝ := fun _ => 1
    let α : Fin 2 → ℝ := ![1 / ε, 1]
    let π : Alloc 2 K → ℝ := pointMass (canonAlloc 2 K)
    IsInstance v c ∧
    (∀ j : Fin K, uniformBids α v (0, j) = (if (j : ℕ) = 0 then (K : ℝ) / ε else 1) ∧
      uniformBids α v (1, j) = 1) ∧
    (∀ t : Fin (2 * K), (t : ℕ) < K → (canonAlloc 2 K t).1 = 0) ∧
    expValue v c π 0 = K + ((K : ℝ) - 1) * ε ∧ expValue v c π 1 = 0 ∧
    (∀ M : Mechanism, IsAutobidEq v c (1 / ε) M α π ∧
      expPayment M c (uniformBids α v) π 0 = K ∧ expPayment M c (uniformBids α v) π 1 = 0) ∧
    expect π (welfare v c) = K + ((K : ℝ) - 1) * ε ∧
    optWelfare v c = 2 * (K : ℝ) - 1 ∧
    optWelfare v c / expect π (welfare v c) = (2 * (K : ℝ) - 1) / (K + ((K : ℝ) - 1) * ε) ∧
    (∀ K' : ℕ, 1 ≤ K' →
      Filter.Tendsto (fun e : ℝ => (2 * (K' : ℝ) - 1) / (K' + ((K' : ℝ) - 1) * e))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 * (K' : ℝ) - 1) / K'))) ∧
    Filter.Tendsto (fun K' : ℕ => (2 * (K' : ℝ) - 1) / K') Filter.atTop (nhds 2) := by sorry

end AutobidShopping

-- Prove2me | Theorems.hex_d9.hex_f7.Thm_AutobidShopping_claim_3
-- name    : AutobidShopping.claim_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:18:10.094304+00:00
-- url     : https://prove2.me/theorems/d9f784fb-52e6-52a4-b41a-e2a1fd5b9373
-- title:
--   Claim 3 — Wel(a) + Rev^M(a) ≥ Wel_opt for every valid ranking
-- statement:
--   Let $M\in\{GSP,VCG\}$ and $b_{ij}=\alpha_i v_{ij}$ with $\alpha_i\ge1$ for every bidder. For every ranking $a$ valid under $b$ — in particular every ranking in the support of an autobidding equilibrium $\pi$ — $\mathrm{Wel}(a)+\mathrm{Rev}^M(a,b)\ge\mathrm{Wel}_{opt}$.
--
--   Differences from the source:
--   - encoding: bidders [n], items [m], ranks 1..nm; Ω = the permutations of the nm items; π a probability distribution over Ω → 0-based Fin n, Fin m and ranks Fin (n*m); Alloc n m = Fin (n*m) ≃ Fin n × Fin m; π : Alloc n m → ℝ with π ≥ 0 and Σ π = 1; reason: Lean convention; the same objects (Ω is finite, so a distribution is a nonnegative weight function summing to 1)
--   - generalization: n, m, K ≥ 1 and implicitly K ≤ nm (a(k) is only defined for k ≤ nm) → any n, m, K ∈ ℕ; the click-through rate of a rank beyond K is 0 (ctr); reason: for n, m, K ≥ 1 and K ≤ nm the model is exactly the paper's; the extra instances are degenerate (no bidders or items, unusable slots)
--   - reading: c_1 ≥ ⋯ ≥ c_K with c_1 ≤ 1 (WLOG, p. 5); c_K ≥ 0 left implicit → Antitone c and 0 ≤ c_k ≤ 1 for every k (IsInstance); reason: click-through rates are nonnegative; Lemma 2's layered sums use c_k − c_{k+1} ≥ 0 with c_{K+1} = 0; with monotonicity this is c_1 ≤ 1 and c_K ≥ 0
--   - generalization: any allocation a in the support of an autobidding equilibrium π (α ∈ [1, A]^n) → every a valid under b = αv with α ∈ [1, ∞)^n; reason: by condition (a) of Definition 1 every ranking in the support of an equilibrium is valid under its bids, and α ∈ [1, A]^n ⊆ [1, ∞)^n; the proof (Lemma 2) uses only validity and α_i ≥ 1
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Claim 3, p. 13

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments

namespace AutobidShopping

/-- **Claim 3** (Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored
Shopping, arXiv:2602.21966v2, Claim 3, p. 13). For any allocation `a` in the support of `π`,
`Wel(a) + Rev^M(a) ≥ Wel_opt`.

**Formalization Note.** Stated for every ranking `a` valid under uniform bids `b = αv` with
`α ∈ [1, ∞)^n`, for both payment rules. Every allocation in the support of an autobidding
equilibrium `π` (Definition 1) is such an `a` (condition (a), with `α ∈ [1, A]^n`), so this
specializes to the printed claim; `Rev^M(a) = Rev^M(a, b)` with the equilibrium bids. -/
theorem claim_3 {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (M : Mechanism) (α : Fin n → ℝ) (hα : ∀ i, 1 ≤ α i) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) :
    optWelfare v c ≤ welfare v c a + revenue M c (uniformBids α v) a := by sorry

end AutobidShopping

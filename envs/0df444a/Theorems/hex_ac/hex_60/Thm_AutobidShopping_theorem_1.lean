-- Prove2me | Theorems.hex_ac.hex_60.Thm_AutobidShopping_theorem_1
-- name    : AutobidShopping.theorem_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:20:21.186591+00:00
-- url     : https://prove2.me/theorems/ac60dc78-f62c-5591-97e9-5e47ff56fb71
-- title:
--   Theorem 1 — an autobidding equilibrium exists for GSP and for VCG
-- statement:
--   For every instance — $n$ bidders with $m$ items each, $K$ slots, values $v_{ij}\ge0$ non-increasing in $j$, click-through rates $1\ge c_1\ge\dots\ge c_K\ge0$ — every cap $A\ge1$ and each payment rule $M\in\{GSP,VCG\}$, there exist multipliers $\alpha\in[1,A]^n$ and a probability distribution $\pi$ over all rankings of the $nm$ items forming an autobidding equilibrium (Definition 1): every ranking in the support of $\pi$ is valid for the bids $b_{ij}=\alpha_i v_{ij}$, $V_i(\pi)\ge P^M_i(\pi,b)$ for every bidder $i$, and $V_i(\pi)>P^M_i(\pi,b)$ implies $\alpha_i=A$.
--
--   Differences from the source:
--   - encoding: bidders [n], items [m], ranks 1..nm; Ω = the permutations of the nm items; π a probability distribution over Ω → 0-based Fin n, Fin m and ranks Fin (n*m); Alloc n m = Fin (n*m) ≃ Fin n × Fin m; π : Alloc n m → ℝ with π ≥ 0 and Σ π = 1; reason: Lean convention; the same objects (Ω is finite, so a distribution is a nonnegative weight function summing to 1)
--   - generalization: n, m, K ≥ 1 and implicitly K ≤ nm (a(k) is only defined for k ≤ nm) → any n, m, K ∈ ℕ; the click-through rate of a rank beyond K is 0 (ctr); reason: for n, m, K ≥ 1 and K ≤ nm the model is exactly the paper's; the extra instances are degenerate (no bidders or items, unusable slots)
--   - reading: c_1 ≥ ⋯ ≥ c_K with c_1 ≤ 1 (WLOG, p. 5); c_K ≥ 0 left implicit → Antitone c and 0 ≤ c_k ≤ 1 for every k (IsInstance); reason: click-through rates are nonnegative; Lemma 2's layered sums use c_k − c_{k+1} ≥ 0 with c_{K+1} = 0; with monotonicity this is c_1 ≤ 1 and c_K ≥ 0
--   - generalization: the cap A is 'a sufficiently large number relative to the instance parameters' (p. 8) → every cap A (A ≥ 1 where existence is claimed); reason: the arguments never use the size of A; every sufficiently large cap is covered
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Theorem 1, p. 9

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
import Definitions.hex_cf.hex_53.Def_AutobidShopping_Equilibrium

namespace AutobidShopping

/-- **Theorem 1** (Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in
Sponsored Shopping, arXiv:2602.21966v2, Theorem 1, p. 9). For any position auction with payment
rule `M ∈ {GSP, VCG}` there exists an autobidding equilibrium `(α, π)` satisfying Definition 1.

**Formalization Note.** Every instance: any numbers `n` of bidders, `m` of items per bidder and
`K` of slots, values `v_ij ≥ 0` non-increasing in `j`, click-through rates
`1 ≥ c_1 ≥ ⋯ ≥ c_K ≥ 0` (`IsInstance`), every cap `A ≥ 1` and both payment rules. The
equilibrium `(α, π)` has `α ∈ [1, A]^n` and `π` a probability distribution over all `(nm)!`
rankings, with (a) validity of every ranking in the support under `b = αv`, (b) ROI feasibility
and (c) maximal autobidding (`IsAutobidEq`). The click-through rate of a rank beyond `K` is `0`,
which also covers `K > nm`. -/
theorem theorem_1 {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (A : ℝ) (hA : 1 ≤ A) (M : Mechanism) :
    ∃ (α : Fin n → ℝ) (π : Alloc n m → ℝ), IsAutobidEq v c A M α π := by sorry

end AutobidShopping

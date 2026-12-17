-- Prove2me | Theorems.hex_9c.hex_96.Thm_AutobidShopping_claim_5
-- name    : AutobidShopping.claim_5
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:18.401821+00:00
-- url     : https://prove2.me/theorems/9c96ef37-dbe7-5f0f-9191-edcd7a2b4e64
-- title:
--   Claim 5 — VCG replacement items outbid the displaced optimal items (corrected: uniform bids b = αv with α_i ≥ 0)
-- statement:
--   Let $b_{ij}=\alpha_i v_{ij}$ with $\alpha_i\ge0$ for every bidder, let $a$ be a ranking valid under $b$ and $a_{opt}$ the value ranking with ties broken by $a$. For every $k$,
--   $$\sum_i\sum_{(u,j)\in R_k(i)} b_{uj}\ \ge\ \sum_{(i,j)\in S_k(a_{opt})\setminus S_k(a)} b_{ij},$$
--   where $R_k(i)=S_k(a_{-i})\setminus S_k(a)$ and $S_k(a_{-i})$ is the set of the first $k$ items of $a$ once bidder $i$'s items are deleted.
--
--   Differences from the source:
--   - encoding: bidders [n], items [m], ranks 1..nm; Ω = the permutations of the nm items; π a probability distribution over Ω → 0-based Fin n, Fin m and ranks Fin (n*m); Alloc n m = Fin (n*m) ≃ Fin n × Fin m; π : Alloc n m → ℝ with π ≥ 0 and Σ π = 1; reason: Lean convention; the same objects (Ω is finite, so a distribution is a nonnegative weight function summing to 1)
--   - generalization: n, m, K ≥ 1 and implicitly K ≤ nm (a(k) is only defined for k ≤ nm) → any n, m, K ∈ ℕ; the click-through rate of a rank beyond K is 0 (ctr); reason: for n, m, K ≥ 1 and K ≤ nm the model is exactly the paper's; the extra instances are degenerate (no bidders or items, unusable slots)
--   - reading: c_1 ≥ ⋯ ≥ c_K with c_1 ≤ 1 (WLOG, p. 5); c_K ≥ 0 left implicit → Antitone c and 0 ≤ c_k ≤ 1 for every k (IsInstance); reason: click-through rates are nonnegative; Lemma 2's layered sums use c_k − c_{k+1} ≥ 0 with c_{K+1} = 0; with monotonicity this is c_1 ≤ 1 and c_K ≥ 0
--   - correction: the setting of Lemma 3/4: fix bids b (arbitrary) and a valid allocation a under b → b = uniformBids α v (b_ij = α_i v_ij) with α_i ≥ 0 for every bidder i (covers the paper's α ∈ [1, A]^n); a valid under b; reason: for arbitrary bids the claim fails: one bidder with v = (1, 0) and bids (1, 5) (not proportional to v), a ranking item 2 first, k = 1: the left side is 0 and the right side 1; two bidders with one item each, v = (1, 1), α = (1, −1), k = 1: the left side is −1 and the right side 0; the proof uses Claim 4 for the bidders with positive bids and b ≥ 0 (pp. 18–19); see DISPROOF.md
--   - generalization: a fixed k ∈ [K] → every k ∈ ℕ; reason: the claim's argument does not use k ≤ K; for k ≥ nm both sides concern all items
--   - encoding: a_opt: all items ranked by v_ij decreasingly, ties broken in favour of the item earlier in a (p. 15) → optAlloc v a = (Tuple.sort (rank t ↦ v(a t) in the order dual)).trans a; reason: Tuple.sort orders lexicographically by (key, original rank), so equal values keep their order in a: exactly the paper's construction
--   - reading: S_k(a_{−i}) = 'the optimal set of top k items when i is excluded' (p. 17) → the first k items of a after deleting bidder i's items (topSetWithout a i k); reason: a is valid under b ≥ 0, so this set is a top-k set of b_{−i}; with ties several sets are optimal but all have the same bid sum, and the paper's description 'items of S_k(a) not owned by i, filled with the highest-bidding items from outside S_k(a)' (p. 18) is this set
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Claim 5, p. 18

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b3.hex_f3.Def_AutobidShopping_PoASets

namespace AutobidShopping

open Finset

/-- **Claim 5** (Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored
Shopping, arXiv:2602.21966v2, Claim 5, p. 18). For any `k`,
`Σ_i Σ_{(u,j) ∈ R_k(i)} b_uj ≥ Σ_{(i,j) ∈ S_k(a_opt) \ S_k(a)} b_ij`.

**Formalization Note.** Corrected setting: `a` is valid under the uniform bids `b = αv` of
Section 2.4 with `α_i ≥ 0` for every bidder (the claim fails for arbitrary bids: non-proportional
bids, or a bidder with `α_i < 0`; see DISPROOF.md); every `α ∈ [0, ∞)^n` is covered, which
contains the paper's `[1, A]^n`. `a_opt` is the constructed `optAlloc v a` (p. 15).
`R_k(i) = S_k(a_{−i}) \ S_k(a)` with `S_k(a_{−i})` read as the first `k` items of `a` after
deleting bidder `i`'s items (`replacementSet`), one of the optimal top-`k` sets without `i`; all
such sets have the same bid sum. Stated for every `k ∈ ℕ`. -/
theorem claim_5 {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) (k : ℕ) :
    ∑ x ∈ topSet (optAlloc v a) k \ topSet a k, uniformBids α v x ≤
      ∑ i : Fin n, ∑ x ∈ replacementSet a i k, uniformBids α v x := by sorry

end AutobidShopping

-- Prove2me | Theorems.hex_96.hex_c8.Thm_AutobidShopping_claim_4
-- name    : AutobidShopping.claim_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:17:55.328685+00:00
-- url     : https://prove2.me/theorems/96c856b5-7ec8-509b-b3c2-273800ffb2a5
-- title:
--   Claim 4 — no bidder owns items of both M_k and O_k (corrected: uniform bids b = αv with α_i > 0)
-- statement:
--   Let $b_{ij}=\alpha_i v_{ij}$ with $\alpha_i>0$ for every bidder, let $a$ be a ranking valid under $b$, and let $a_{opt}$ rank all items by true value, ties broken in favour of the item earlier in $a$. For every $k$, with $M_k=S_k(a)\setminus S_k(a_{opt})$ and $O_k=S_k(a_{opt})\setminus S_k(a)$: for any item $(i,j)\in M_k$ and any item $(i',j')\in O_k$, $i\ne i'$.
--
--   Differences from the source:
--   - encoding: bidders [n], items [m], ranks 1..nm; Ω = the permutations of the nm items; π a probability distribution over Ω → 0-based Fin n, Fin m and ranks Fin (n*m); Alloc n m = Fin (n*m) ≃ Fin n × Fin m; π : Alloc n m → ℝ with π ≥ 0 and Σ π = 1; reason: Lean convention; the same objects (Ω is finite, so a distribution is a nonnegative weight function summing to 1)
--   - generalization: n, m, K ≥ 1 and implicitly K ≤ nm (a(k) is only defined for k ≤ nm) → any n, m, K ∈ ℕ; the click-through rate of a rank beyond K is 0 (ctr); reason: for n, m, K ≥ 1 and K ≤ nm the model is exactly the paper's; the extra instances are degenerate (no bidders or items, unusable slots)
--   - reading: c_1 ≥ ⋯ ≥ c_K with c_1 ≤ 1 (WLOG, p. 5); c_K ≥ 0 left implicit → Antitone c and 0 ≤ c_k ≤ 1 for every k (IsInstance); reason: click-through rates are nonnegative; Lemma 2's layered sums use c_k − c_{k+1} ≥ 0 with c_{K+1} = 0; with monotonicity this is c_1 ≤ 1 and c_K ≥ 0
--   - correction: the setting of Lemma 3/4: fix bids b (arbitrary) and a valid allocation a under b → b = uniformBids α v (b_ij = α_i v_ij) with α_i > 0 for every bidder i (covers the paper's α ∈ [1, A]^n); a valid under b; reason: for arbitrary bids the claim fails: one bidder with v = (1, 0) and bids (0, 0) (α_1 = 0), or bids (1, 5) (not proportional to v), with a ranking item 2 first; a negative multiplier fails the same way; the proof uses only that within a bidder the bids are a positive multiple of the values ('the induced bids are multiplicative and monotone', p. 16); see DISPROOF.md
--   - generalization: a fixed k ∈ [K] → every k ∈ ℕ; reason: the claim's argument does not use k ≤ K; for k ≥ nm both sides concern all items
--   - encoding: a_opt: all items ranked by v_ij decreasingly, ties broken in favour of the item earlier in a (p. 15) → optAlloc v a = (Tuple.sort (rank t ↦ v(a t) in the order dual)).trans a; reason: Tuple.sort orders lexicographically by (key, original rank), so equal values keep their order in a: exactly the paper's construction
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Claim 4, p. 16

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b3.hex_f3.Def_AutobidShopping_PoASets

namespace AutobidShopping

/-- **Claim 4** (Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored
Shopping, arXiv:2602.21966v2, Claim 4, p. 16). For any item `(i, j) ∈ M_k` and any item
`(i', j') ∈ O_k`, it must hold that `i ≠ i'`. Here `M_k = S_k(a) \ S_k(a_opt)`,
`O_k = S_k(a_opt) \ S_k(a)`, and `a_opt` ranks all items by true value with ties broken in favour
of the item earlier in `a` (p. 15).

**Formalization Note.** Corrected setting: `a` is valid under the uniform bids `b = αv` of
Section 2.4 with `α_i > 0` for every bidder (the proof uses only that within a bidder the bids
`b_ij = α_i v_ij` are a positive multiple of the values). The claim fails for arbitrary bids
(non-proportional bids, or a bidder with `α_i ≤ 0`; see DISPROOF.md), and holds for every
`α ∈ (0, ∞)^n`, which contains the paper's `[1, A]^n`. `a_opt` is the constructed `optAlloc v a`.
Stated for every `k ∈ ℕ`, not only `k ∈ [K]`. -/
theorem claim_4 {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ) (hI : IsInstance v c)
    (α : Fin n → ℝ) (hα : ∀ i, 0 < α i) (a : Alloc n m)
    (ha : IsValid (uniformBids α v) a) (k : ℕ) :
    ∀ x ∈ topSet a k \ topSet (optAlloc v a) k,
      ∀ y ∈ topSet (optAlloc v a) k \ topSet a k, x.1 ≠ y.1 := by sorry

end AutobidShopping

-- Prove2me | Theorems.hex_64.hex_35.Thm_AutobidShopping_theorem_3
-- name    : AutobidShopping.theorem_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:20:02.324377+00:00
-- url     : https://prove2.me/theorems/643503c5-e6ba-58e4-8862-fc12f2f27d69
-- title:
--   Theorem 3 — Price of Anarchy at most 2 for GSP and VCG, tight for both
-- statement:
--   (i) For every instance, every cap $A$, each $M\in\{GSP,VCG\}$ and every autobidding equilibrium $(\alpha,\pi)$ (Definition 1), $\mathrm{Wel}(\pi)\ge\frac12\mathrm{Wel}_{opt}$, i.e. $\mathrm{Wel}_{opt}\le 2\,\mathrm{Wel}(\pi)$. (ii) The bound is tight for both mechanisms: for each $M\in\{GSP,VCG\}$ and every $\delta>0$ there exist an instance, a cap $A$ and an autobidding equilibrium $(\alpha,\pi)$ for $M$ with $\mathrm{Wel}(\pi)>0$ and $\mathrm{Wel}_{opt}>(2-\delta)\,\mathrm{Wel}(\pi)$.
--
--   Differences from the source:
--   - encoding: bidders [n], items [m], ranks 1..nm; Ω = the permutations of the nm items; π a probability distribution over Ω → 0-based Fin n, Fin m and ranks Fin (n*m); Alloc n m = Fin (n*m) ≃ Fin n × Fin m; π : Alloc n m → ℝ with π ≥ 0 and Σ π = 1; reason: Lean convention; the same objects (Ω is finite, so a distribution is a nonnegative weight function summing to 1)
--   - generalization: n, m, K ≥ 1 and implicitly K ≤ nm (a(k) is only defined for k ≤ nm) → any n, m, K ∈ ℕ; the click-through rate of a rank beyond K is 0 (ctr); reason: for n, m, K ≥ 1 and K ≤ nm the model is exactly the paper's; the extra instances are degenerate (no bidders or items, unusable slots)
--   - reading: c_1 ≥ ⋯ ≥ c_K with c_1 ≤ 1 (WLOG, p. 5); c_K ≥ 0 left implicit → Antitone c and 0 ≤ c_k ≤ 1 for every k (IsInstance); reason: click-through rates are nonnegative; Lemma 2's layered sums use c_k − c_{k+1} ≥ 0 with c_{K+1} = 0; with monotonicity this is c_1 ≤ 1 and c_K ≥ 0
--   - generalization: the cap A is 'a sufficiently large number relative to the instance parameters' (p. 8) → every cap A (A ≥ 1 where existence is claimed); reason: the arguments never use the size of A; every sufficiently large cap is covered
--   - reading: 'this bound is tight for both mechanisms' → for each M and every δ > 0 there are an instance, a cap A and an equilibrium with Wel(π) > 0 and Wel_opt > (2 − δ) Wel(π); reason: tightness of a PoA bound means that no constant below 2 bounds Wel_opt / Wel(π); Example 2's limit (p. 15) is the paper's evidence
-- source:
--   Dütting, Li, Paes Leme, Spendlove and Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Theorem 3, p. 12

import Mathlib
import Definitions.hex_3d.hex_d2.Def_AutobidShopping_Model
import Definitions.hex_b8.hex_47.Def_AutobidShopping_Payments
import Definitions.hex_cf.hex_53.Def_AutobidShopping_Equilibrium

namespace AutobidShopping

/-- **Theorem 3** (Price of Anarchy for GSP and VCG) (Dütting, Li, Paes Leme, Spendlove and
Teng, Autobidding Equilibria in Sponsored Shopping, arXiv:2602.21966v2, Theorem 3, p. 12).
Consider a position auction with payment rule `M ∈ {GSP, VCG}`. For any autobidding equilibrium
`(α, π)` satisfying Definition 1, `Wel(π) ≥ Wel_opt / 2`. Therefore the Price of Anarchy of
autobidding equilibria in GSP and VCG is at most `2`. Furthermore, this bound is tight for both
mechanisms.

**Formalization Note.** Two clauses.
(i) Bound: for every instance, every cap `A`, both payment rules and every autobidding
equilibrium `(α, π)`, `Wel_opt ≤ 2 · Wel(π)` with `Wel(π) = E_{a∼π} Wel(a)`.
(ii) Tightness, for each payment rule `M` separately: for every `δ > 0` there are an instance, a
cap `A` and an autobidding equilibrium `(α, π)` for `M` with `Wel(π) > 0` and
`Wel_opt > (2 − δ) · Wel(π)`, i.e. the ratio `Wel_opt / Wel(π)` exceeds `2 − δ`; so no constant
below `2` bounds the Price of Anarchy. -/
theorem theorem_3 :
    (∀ {n m K : ℕ} (v : Item n m → ℝ) (c : Fin K → ℝ), IsInstance v c →
      ∀ (A : ℝ) (M : Mechanism) (α : Fin n → ℝ) (π : Alloc n m → ℝ),
        IsAutobidEq v c A M α π → optWelfare v c ≤ 2 * expect π (welfare v c)) ∧
    (∀ (M : Mechanism) (δ : ℝ), 0 < δ →
      ∃ (n m K : ℕ) (v : Item n m → ℝ) (c : Fin K → ℝ) (A : ℝ) (α : Fin n → ℝ)
        (π : Alloc n m → ℝ),
        IsInstance v c ∧ IsAutobidEq v c A M α π ∧ 0 < expect π (welfare v c) ∧
          (2 - δ) * expect π (welfare v c) < optWelfare v c) := by sorry

end AutobidShopping

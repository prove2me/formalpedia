-- Prove2me | Theorems.hex_7b.hex_ef.Thm_EqualPay_theorem_5_3
-- name    : EqualPay.theorem_5_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:36.782366+00:00
-- url     : https://prove2.me/theorems/7befebcb-150b-5bd2-b3fb-26d2b042e9e6
-- title:
--   Theorem 5.3 — price of equality O(log n/log log n) for XOS rewards: an equal-pay contract keeps ln ln n/(1980 ln n) of any contract's profit
-- statement:
--   For every $n\ge3$, every instance with XOS $f$ (combinatorial actions), every contract $\alpha^\star$ and every $S^\star\in NE(\alpha^\star)$ there are an equal-pay contract $\alpha$ and $S\in NE(\alpha)$ with $(1-\sum_i\alpha_i)f(S)\ge\frac{\ln\ln n}{1980\ln n}(1-\sum_i\alpha^\star_i)f(S^\star)$.
--
--   Differences from the source:
--   - reading: Ω(log log n/log n) → the explicit ln ln n/(1980 ln n) for every n ≥ 3; reason: the proof's constant (min of Lemma 5.5's 2/9 and Lemma 5.8's factor, pp. 26–27); for n ≤ 2, ln ln n is ≤ 0 or undefined, and with Σα⋆ > 1 and n = 2 the explicit form would fail
--   - encoding: agents A = [n], actions T with disjoint action sets T_i → Fin n agents, Fin m actions and an owner map (T_i = owner⁻¹(i)); reason: every finite instance is a relabelling of one with numbered agents and actions; the owner fibres are exactly disjoint action sets
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Theorem 5.3, p. 23 (proof pp. 26–27); Main Theorem 4, p. 5

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses

set_option autoImplicit false

namespace EqualPay

/-- **Theorem 5.3** (arXiv:2601.15478v2, p. 23; proof pp. 26–27; Main Theorem 4, p. 5). For any combinatorial-actions
instance with XOS `f`, any contract `α⋆` and any equilibrium `S⋆ ∈ NE(α⋆)`, there exist an equal-pay contract `α`
and `S ∈ NE(α)` such that `(1 − Σ_i α_i) f(S) ≥ Ω(log log n/log n)(1 − Σ_i α⋆_i) f(S⋆)`.

**Formalization Note** `Ω(log log n/log n)` is the proof's explicit `ln ln n/(1980 ln n)` (the minimum of Lemma
5.5's `2/9` and Lemma 5.8's factor), for every `n ≥ 3` (for `n ≤ 2` the expression `ln ln n` is `≤ 0` or undefined). -/
theorem theorem_5_3 {n m : ℕ} (hn : 3 ≤ n) (I : Instance n m) (hI : I.IsValid) (hxos : IsXOS I.f)
    (αs : Fin n → ℝ) (hαs : IsContract αs) (Ss : Finset (Fin m)) (hSs : I.IsNE αs Ss) :
    ∃ (α : Fin n → ℝ) (S : Finset (Fin m)), IsContract α ∧ IsEqualPay α ∧ I.IsNE α S ∧
      Real.log (Real.log n) / (1980 * Real.log n) * I.principalUtil αs Ss ≤ I.principalUtil α S := by sorry

end EqualPay

-- Prove2me | Theorems.hex_71.hex_49.Thm_EqualPay_theorem_C_1
-- name    : EqualPay.theorem_C_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:40.804369+00:00
-- url     : https://prove2.me/theorems/7149d5b5-5f42-5327-ae15-0ba0e55d053e
-- title:
--   Theorem C.1 — for subadditive f the best single-agent contract is an 80n-approximation
-- statement:
--   For every instance with subadditive $f$, every contract $\alpha^\star$ and every $S^\star\in NE(\alpha^\star)$ there are a contract $\alpha$ paying at most one agent and $S\in NE(\alpha)$ with $(1-\sum_i\alpha_i)f(S)\ge\frac1{80n}(1-\sum_i\alpha^\star_i)f(S^\star)$.
--
--   Differences from the source:
--   - reading: O(n)-approximation → the explicit factor 1/(80n), stated for every (α⋆, S⋆); reason: the proof's constant (p. 39); comparing with every contract is comparing with the optimum
--   - encoding: a single-agent contract (only agent k paid) → at most one non-zero payment (IsSingleAgent); reason: the zero contract pays no agent and is the single-agent contract with α_k = 0
--   - encoding: agents A = [n], actions T with disjoint action sets T_i → Fin n agents, Fin m actions and an owner map (T_i = owner⁻¹(i)); reason: every finite instance is a relabelling of one with numbered agents and actions; the owner fibres are exactly disjoint action sets
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Theorem C.1, p. 38 (proof pp. 38–39)

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses

set_option autoImplicit false

namespace EqualPay

/-- **Theorem C.1** (arXiv:2601.15478v2, p. 38; proof pp. 38–39). When `f` is subadditive, the optimal single-agent
contract is an `O(n)`-approximation of the optimal unconstrained contract.

**Formalization Note** The proof's explicit form: for every contract `α⋆` and `S⋆ ∈ NE(α⋆)` there are a contract
`α` paying at most one agent and `S ∈ NE(α)` with `u_P(α, S) ≥ u_P(α⋆, S⋆)/(80n)`. -/
theorem theorem_C_1 {n m : ℕ} (I : Instance n m) (hI : I.IsValid) (hsub : IsSubadditive I.f)
    (αs : Fin n → ℝ) (hαs : IsContract αs) (Ss : Finset (Fin m)) (hSs : I.IsNE αs Ss) :
    ∃ (α : Fin n → ℝ) (S : Finset (Fin m)), IsContract α ∧ IsSingleAgent α ∧ I.IsNE α S ∧
      I.principalUtil αs Ss / (80 * n) ≤ I.principalUtil α S := by sorry

end EqualPay

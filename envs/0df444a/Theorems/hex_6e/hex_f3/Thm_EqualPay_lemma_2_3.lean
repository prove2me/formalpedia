-- Prove2me | Theorems.hex_6e.hex_f3.Thm_EqualPay_lemma_2_3
-- name    : EqualPay.lemma_2_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:13.028484+00:00
-- url     : https://prove2.me/theorems/6ef3b1bb-7dd9-560a-801a-0c895828a465
-- title:
--   Lemma 2.3 (Modified Doubling Lemma) — every equilibrium of 2α keeps half the reward of an α-subset-stable profile
-- statement:
--   Let the instance satisfy the standing assumptions with submodular $f$, let $\alpha\ge0$ be a share vector and $S$ subset-stable with respect to $\alpha$ with $S_i=\emptyset$ whenever $\alpha_i=0$. Then every $S^\dagger\in NE(2\alpha)$ satisfies $f(S^\dagger)\ge f(S)/2$.
--
--   Differences from the source:
--   - generalization: a contract α ∈ [0,1]^A → any share vector α ≥ 0; reason: the proof never uses α ≤ 1 (and NE(2α) is already about a vector outside [0,1]^A); contracts are a special case
--   - encoding: agents A = [n], actions T with disjoint action sets T_i → Fin n agents, Fin m actions and an owner map (T_i = owner⁻¹(i)); reason: every finite instance is a relabelling of one with numbered agents and actions; the owner fibres are exactly disjoint action sets
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Lemma 2.3, p. 11 (proof Appendix F.1, p. 42)

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses

set_option autoImplicit false

namespace EqualPay

/-- **Lemma 2.3** (Modified Doubling Lemma; arXiv:2601.15478v2, p. 11, proof Appendix F.1, p. 42). Suppose `f` is
submodular. Let `S` be subset-stable with respect to `α` with `S_i = ∅` for every `i` with `α_i = 0`. Then every
equilibrium `S†` of `2α` has `f(S†) ≥ f(S)/2`.

**Formalization Note** `α` is any share vector with `α ≥ 0` (the proof never uses `α ≤ 1`, and `2α` leaves
`[0,1]^A` anyway); a contract is the special case. -/
theorem lemma_2_3 {n m : ℕ} (I : Instance n m) (hI : I.IsValid) (hsub : IsSubmodular I.f)
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) (S : Finset (Fin m)) (hS : I.IsSubsetStable α S)
    (hzero : ∀ i, α i = 0 → I.part S i = ∅) (Sd : Finset (Fin m)) (hSd : I.IsNE (fun i => 2 * α i) Sd) :
    I.f S / 2 ≤ I.f Sd := by sorry

end EqualPay

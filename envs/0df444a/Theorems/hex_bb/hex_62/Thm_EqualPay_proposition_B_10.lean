-- Prove2me | Theorems.hex_bb.hex_62.Thm_EqualPay_proposition_B_10
-- name    : EqualPay.proposition_B_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:39.957274+00:00
-- url     : https://prove2.me/theorems/bb622030-8bfb-56f8-9120-432990f6cc45
-- title:
--   Proposition B.10 — for every BEST objective an unconstrained pair reaches 1/8 while equal-pay pairs stay ≤ 2/√n
-- statement:
--   For every $n\ge16$ there is a binary-action instance with $n$ agents and subadditive $f:2^A\to[0,1]$ such that for every objective $\varphi$ that is BEST on it: some Appendix B contract $\alpha^\star$ and $S^\star\in NE(\alpha^\star)$ have $\varphi(\alpha^\star,S^\star)\ge1/8$, and every equal-pay Appendix B contract $\alpha$ and $S\in NE(\alpha)$ have $\varphi(\alpha,S)\le2/\sqrt n$.
--
--   Differences from the source:
--   - reading: there exists an instance → for every n ≥ 16 an instance with n agents; reason: the bound depends on n; Proposition 5.9's proof assumes n ≥ 16 without loss of generality
--   - reading: an (unconstrained) contract α⋆ → an Appendix B contract (Σ α⋆ ≤ 1); reason: p. 33; the proof's α⋆ has Σ α⋆ = (n − 1)/(2n) + 1/4 < 1
--   - generalization: φ a BEST objective (Definitions B.1, B.2: BEST on every instance, computed by a polynomial-time value-oracle algorithm) → φ any real function of (α, S) that is BEST on the given instance; reason: the statement concerns one instance; every BEST objective restricts to one that is BEST on it
--   - encoding: a binary-action instance (|T_i| = 1) → an instance with m = n and owner = id; reason: every binary-action instance is a relabelling of one whose i-th action belongs to agent i
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Proposition B.10, p. 36

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_50.hex_c4.Def_EqualPay_BEST

set_option autoImplicit false

namespace EqualPay

/-- **Proposition B.10** (arXiv:2601.15478v2, p. 36). There exists an instance with subadditive `f` such that for any
BEST objective `φ` there exist an (unconstrained) contract `α⋆` and equilibrium `S⋆` with `φ(α⋆, S⋆) ≥ 1/8`, but for
any equal-pay contract `α` with `Σ_i α_i ≤ 1` and equilibrium `S`, `φ(α, S) ≤ 2/√n`.

**Formalization Note** For every `n ≥ 16` (Proposition 5.9's proof assumes it without loss of generality) a
binary-action instance (`owner = id`) with `n` agents, `f(∅) = 0` and `f : 2^A → [0, 1]`; `φ` is any objective BEST
on the instance and all contracts are Appendix B contracts (`Σα ≤ 1`, p. 33). -/
theorem proposition_B_10 (n : ℕ) (hn : 16 ≤ n) :
    ∃ I : Instance n n, I.owner = id ∧ I.IsValid ∧ IsSubadditive I.f ∧
      ∀ φ : (Fin n → ℝ) → Finset (Fin n) → ℝ, I.IsBESTOn φ →
        (∃ (αs : Fin n → ℝ) (Ss : Finset (Fin n)), IsIRContract αs ∧ I.IsNE αs Ss ∧ 1 / 8 ≤ φ αs Ss) ∧
        ∀ (α : Fin n → ℝ) (S : Finset (Fin n)), IsIRContract α → IsEqualPay α → I.IsNE α S →
          φ α S ≤ 2 / Real.sqrt n := by sorry

end EqualPay

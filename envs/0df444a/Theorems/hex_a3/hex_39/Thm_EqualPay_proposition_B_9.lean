-- Prove2me | Theorems.hex_a3.hex_39.Thm_EqualPay_proposition_B_9
-- name    : EqualPay.proposition_B_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:15.978298+00:00
-- url     : https://prove2.me/theorems/a339d71d-43c6-5b37-b1b3-8c8d4e2faee9
-- title:
--   Proposition B.9 — one additive instance has price of equality Ω(log n/log log n) for every BEST objective
-- statement:
--   There are $c>0$ and $n_0$ such that for every $n\ge n_0$ one binary-action instance with additive $f:2^A\to[0,1]$ satisfies, for every objective $\varphi$ that is BEST on it: $OPT^\varphi_{eq}>0$ and $OPT^\varphi_{unc}\ge c\,(\log n/\log\log n)\,OPT^\varphi_{eq}$ (contracts with $\sum\alpha\le1$).
--
--   Differences from the source:
--   - reading: an instance with PoE Ω(log n/log log n) → ∃ c > 0, n₀ such that for every n ≥ n₀ one instance with n agents works for all φ; reason: Ω is asymptotic in n; the instance is chosen before φ, as printed
--   - reading: the price of equality OPT^φ_unc/OPT^φ_eq → multiplicative form with OPT^φ_eq > 0; reason: avoids division
--   - generalization: φ a BEST objective (Definitions B.1, B.2: BEST on every instance, computed by a polynomial-time value-oracle algorithm) → φ any real function of (α, S) that is BEST on the given instance; reason: the statement concerns one instance; every BEST objective restricts to one that is BEST on it
--   - reading: contracts of Appendix B → Appendix B contracts α ∈ [0,1]^A with Σ_i α_i ≤ 1 (IsIRContract); reason: 'we implicitly assume the restriction of all contracts to those which are individually rational for the principal, i.e. Σ α_i ≤ 1' (p. 33)
--   - encoding: a binary-action instance (|T_i| = 1) → an instance with m = n and owner = id; reason: every binary-action instance is a relabelling of one whose i-th action belongs to agent i
--   - encoding: max over contracts and their equilibria (Definition 5.1) → real sSup of the set of values; reason: the set contains u_P(0, ∅) = 0 and is bounded above, so sSup is the maximum whenever it exists
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Proposition B.9, p. 35 (proof pp. 35–36)

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_50.hex_c4.Def_EqualPay_BEST

set_option autoImplicit false

namespace EqualPay

/-- **Proposition B.9** (arXiv:2601.15478v2, p. 35; proof pp. 35–36). There exists an instance with additive `f`
such that the price of equality for any BEST objective `φ` is `Ω(log n/log log n)`.

**Formalization Note** There are `c > 0` and `n₀` such that for every `n ≥ n₀` one binary-action instance
(`owner = id`) with additive `f : 2^A → [0, 1]` satisfies, for every BEST objective `φ` on it,
`0 < OPT^φ_eq` and `OPT^φ_unc ≥ c (log n/log log n) OPT^φ_eq` (contracts with `Σα ≤ 1`). The proof's stray
`γ` ("`ln(3γ ln n)`") is a typo; the bound is Proposition 5.2's. -/
theorem proposition_B_9 :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ I : Instance n n, I.owner = id ∧ I.IsValid ∧ IsAdditive I.f ∧
        ∀ φ : (Fin n → ℝ) → Finset (Fin n) → ℝ, I.IsBESTOn φ →
          0 < I.OPTphiEq φ ∧ c * (Real.log n / Real.log (Real.log n)) * I.OPTphiEq φ ≤ I.OPTphiUnc φ := by sorry

end EqualPay

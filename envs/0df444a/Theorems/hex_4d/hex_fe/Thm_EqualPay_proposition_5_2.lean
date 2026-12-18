-- Prove2me | Theorems.hex_4d.hex_fe.Thm_EqualPay_proposition_5_2
-- name    : EqualPay.proposition_5_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:13.156583+00:00
-- url     : https://prove2.me/theorems/4dfe55f4-70a2-5df2-9e1d-3421854232cb
-- title:
--   Proposition 5.2 — additive rewards with binary actions have price of equality Ω(log n/log log n)
-- statement:
--   There are $c>0$ and $n_0$ such that for every $n\ge n_0$ some binary-action instance with $n$ agents and additive $f:2^A\to[0,1]$ has $OPT_{eq}>0$ and $OPT_{unc}\ge c\,(\log n/\log\log n)\,OPT_{eq}$.
--
--   Differences from the source:
--   - reading: there exists a binary-action instance with PoE Ω(log n/log log n) → ∃ c > 0, n₀ such that for every n ≥ n₀ an instance with n agents has OPT_unc ≥ c (log n/log log n) OPT_eq; reason: Ω is asymptotic in n, so the instance depends on n
--   - reading: the price of equality OPT_unc/OPT_eq → multiplicative form with OPT_eq > 0; reason: avoids division; a zero equal-pay optimum would make the ratio undefined
--   - encoding: a binary-action instance (|T_i| = 1) → an instance with m = n and owner = id; reason: every binary-action instance is a relabelling of one whose i-th action belongs to agent i
--   - encoding: max over contracts and their equilibria (Definition 5.1) → real sSup of the set of values; reason: the set contains u_P(0, ∅) = 0 and is bounded above, so sSup is the maximum whenever it exists
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Proposition 5.2, p. 22 (proof p. 23); Main Theorem 4, p. 5

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses

set_option autoImplicit false

namespace EqualPay

/-- **Proposition 5.2** (arXiv:2601.15478v2, p. 22; proof p. 23; Main Theorem 4, p. 5). There exists a
binary-action instance with additive `f` such that the price of equality is `Ω(log n/log log n)`.

**Formalization Note** `Ω(·)` as: there are `c > 0` and `n₀` such that for every `n ≥ n₀` some binary-action
instance with `n` agents (agents = actions, `owner = id`) and additive `f : 2^A → [0, 1]` has a positive equal-pay
optimum and `OPT_unc ≥ c · (log n/log log n) · OPT_eq` (the price of equality as a ratio of best-equilibrium
optima, Definition 5.1, without division). -/
theorem proposition_5_2 :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∃ I : Instance n n, I.owner = id ∧ I.IsValid ∧ IsAdditive I.f ∧ 0 < I.OPTeq ∧
        c * (Real.log n / Real.log (Real.log n)) * I.OPTeq ≤ I.OPTunc := by sorry

end EqualPay

-- Prove2me | Theorems.hex_6e.hex_bf.Thm_EqualPay_observation_4_1
-- name    : EqualPay.observation_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:22.661142+00:00
-- url     : https://prove2.me/theorems/6ebf92da-f7ad-5cbc-affe-3026bdcbd154
-- title:
--   Observation 4.1 — equal-pay (or γ-equal-pay) approximations transfer to unconstrained contracts when the unconstrained optimum is equal-pay
-- statement:
--   On an instance (standing assumptions) whose unconstrained optimum $OPT_{unc}$ is attained by an equal-pay contract and an equilibrium of it, for every $K\ge0$, every contract $\alpha$ and profile $S$: if $K\,u_P(\alpha,S)\ge OPT_{eq}$ then $K\,u_P(\alpha,S)\ge OPT_{unc}$; and for every $\gamma\ge1$, if $K\,u_P(\alpha,S)\ge OPT_{\gamma\text{-eq}}$ then $K\,u_P(\alpha,S)\ge OPT_{unc}$.
--
--   Differences from the source:
--   - reading: an algorithm achieving a K(n)-approximation on every instance of a class 𝒞 → the per-instance, per-output implication (K · u_P(α, S) ≥ OPT_eq ⇒ K · u_P(α, S) ≥ OPT_unc); reason: the algorithm enters only through its output on each instance; a K-approximation means K · value ≥ OPT
--   - generalization: α the output contract of the algorithm with its equilibrium → any share vector α and any profile S; reason: the implication does not use that α is a contract or S an equilibrium
--   - encoding: max over contracts and their equilibria (Definition 5.1) → real sSup of the set of values; reason: the set contains u_P(0, ∅) = 0 and is bounded above, so sSup is the maximum whenever it exists
--   - encoding: agents A = [n], actions T with disjoint action sets T_i → Fin n agents, Fin m actions and an owner map (T_i = owner⁻¹(i)); reason: every finite instance is a relabelling of one with numbered agents and actions; the owner fibres are exactly disjoint action sets
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Observation 4.1, p. 16

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model

set_option autoImplicit false

namespace EqualPay

/-- **Observation 4.1** (arXiv:2601.15478v2, p. 16). Fix `K : ℕ → [0, ∞)`. If for every instance of a class `𝒞` the
maximum principal utility over unconstrained contracts is attained by an equal-pay contract, then an algorithm
achieving a `K(n)`-approximation to the optimal equal-pay (or γ-equal-pay) contract on `𝒞` achieves a
`K(n)`-approximation over unconstrained contracts on `𝒞`.

**Formalization Note** Stated per instance and per output, which is all the algorithmic wording uses: on an
instance whose unconstrained optimum is attained by an equal-pay contract, every contract `α` and profile `S`
with `K · u_P(α, S) ≥ OPT_eq` (resp. `≥ OPT_γ-eq`, `γ ≥ 1`) satisfy `K · u_P(α, S) ≥ OPT_unc`. -/
theorem observation_4_1 {n m : ℕ} (I : Instance n m) (hI : I.IsValid)
    (hatt : ∃ (α : Fin n → ℝ) (S : Finset (Fin m)), IsContract α ∧ IsEqualPay α ∧ I.IsNE α S ∧
      I.principalUtil α S = I.OPTunc)
    (K : ℝ) (hK : 0 ≤ K) (α : Fin n → ℝ) (S : Finset (Fin m)) :
    (I.OPTeq ≤ K * I.principalUtil α S → I.OPTunc ≤ K * I.principalUtil α S) ∧
    (∀ γ : ℝ, 1 ≤ γ → I.OPTgammaEq γ ≤ K * I.principalUtil α S → I.OPTunc ≤ K * I.principalUtil α S) := by sorry

end EqualPay

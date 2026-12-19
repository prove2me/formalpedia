-- Prove2me | Theorems.hex_55.hex_4c.Thm_EqualPay_theorem_B_12
-- name    : EqualPay.theorem_B_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:25.11551+00:00
-- url     : https://prove2.me/theorems/554c6efd-be2a-5269-87ca-e8bdeb25b8f9
-- title:
--   Theorem B.12 — with 2 agents and 3 actions and submodular (coverage) f, the price of equality for reward is unbounded
-- statement:
--   For every $M>0$ there is an instance with 2 agents, 3 actions and a coverage (hence submodular) $f:2^T\to[0,1]$ (standing assumptions) whose best equal-pay reward over contracts with $\sum\alpha\le1$ is positive and whose best reward over all contracts with $\sum\alpha\le1$ is at least $M$ times it.
--
--   Differences from the source:
--   - reading: the price of equality for f maximization is unbounded → for every M > 0 an instance with OPT^f_eq > 0 and OPT^f_unc ≥ M · OPT^f_eq; reason: unbounded ratio, written without division
--   - generalization: submodular f → coverage f, also asserted submodular; reason: the paper's instance is coverage (Figure 3); the statement asserts both
--   - reading: contracts of Appendix B → Appendix B contracts α ∈ [0,1]^A with Σ_i α_i ≤ 1 (IsIRContract); reason: 'we implicitly assume the restriction of all contracts to those which are individually rational for the principal, i.e. Σ α_i ≤ 1' (p. 33)
--   - encoding: max over contracts and their equilibria (Definition 5.1) → real sSup of the set of values; reason: the set contains u_P(0, ∅) = 0 and is bounded above, so sSup is the maximum whenever it exists
--   - encoding: agents A = [n], actions T with disjoint action sets T_i → Fin n agents, Fin m actions and an owner map (T_i = owner⁻¹(i)); reason: every finite instance is a relabelling of one with numbered agents and actions; the owner fibres are exactly disjoint action sets
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Theorem B.12, p. 37 (with Lemmas B.13, B.14, pp. 37–38)

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_50.hex_c4.Def_EqualPay_BEST

set_option autoImplicit false

namespace EqualPay

/-- **Theorem B.12** (arXiv:2601.15478v2, p. 37). Even with `n = 2` agents and `m = 3` actions, for submodular `f`,
the price of equality for `f` maximization is unbounded.

**Formalization Note** "Unbounded": for every `M > 0` some instance with 2 agents, 3 actions and a coverage (hence
submodular) `f : 2^T → [0, 1]` has a positive best equal-pay reward and best reward `≥ M ·` best equal-pay reward,
both over contracts with `Σα ≤ 1` (Appendix B, p. 33) and their equilibria. -/
theorem theorem_B_12 (M : ℝ) (hM : 0 < M) :
    ∃ I : Instance 2 3, I.IsValid ∧ IsCoverage I.f ∧ IsSubmodular I.f ∧
      0 < I.OPTphiEq (fun _ S => I.f S) ∧ M * I.OPTphiEq (fun _ S => I.f S) ≤ I.OPTphiUnc (fun _ S => I.f S) := by sorry

end EqualPay

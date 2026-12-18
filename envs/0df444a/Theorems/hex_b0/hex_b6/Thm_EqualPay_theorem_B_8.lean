-- Prove2me | Theorems.hex_b0.hex_b6.Thm_EqualPay_theorem_B_8
-- name    : EqualPay.theorem_B_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:43:44.710266+00:00
-- url     : https://prove2.me/theorems/b0b65231-77ea-5056-a0cb-117604623638
-- title:
--   Theorem B.8 — for any BEST objective and XOS f, polynomially many demand queries cannot beat ratio ⌊m^{1/10}⌋/8
-- statement:
--   For every BEST objective $\varphi$ and every degree $d$ there is $m_0$ such that for every $m\ge m_0$ there is $n$ with: for every randomized adaptive demand-query algorithm and valid demand-answer rule asking at most $(n+m)^d$ queries on every run on every valid instance with $n$ agents and $m$ actions, some such instance with XOS $f:2^T\to[0,1]$ satisfies $E[\varphi\text{-value of the output}]\cdot\lfloor m^{1/10}\rfloor\le8\,OPT^\varphi_{unc}$ and $\le8\,OPT^\varphi_{eq}$ (contracts with $\sum\alpha\le1$; the output valued at its best equilibrium; other outputs count 0).
--
--   Differences from the source:
--   - reading: an (expected) approximation ratio of at least Ω(m^{1/10}) → E[value] · ⌊m^{1/10}⌋ ≤ 8 · OPT^φ for all m ≥ m₀(φ, d); reason: the proof of Theorem 4.2 with m = ℓ^10, written without division
--   - reading: polynomially many demand queries → at most (n + m)^d queries on every run, for every d; reason: polynomial in the instance size
--   - generalization: the family m = ℓ^10 of the proof → every m ≥ m₀; reason: it specializes to m = ℓ^10
--   - generalization: a query bound on every instance; algorithms returning contracts → the bound only on valid instances with these n, m; any output, worth 0 unless an Appendix B contract; reason: weaker hypotheses on the algorithm
--   - generalization: φ BEST on every instance → φ BEST on every valid instance with subadditive f; reason: every reward class of Appendix B is subadditive; profit, reward and welfare satisfy (ii) only there
--   - reading: the same lower bound applies to equal-pay contracts → a second conjunct against OPT^φ_eq; reason: OPT^φ_eq ≤ OPT^φ_unc
--   - reading: demand queries with unspecified ties → answers chosen by a rule depending on the prices and the demand set (every such rule); reason: what the transfer argument of Lemma 4.10 needs
--   - reading: contracts of Appendix B → Appendix B contracts α ∈ [0,1]^A with Σ_i α_i ≤ 1 (IsIRContract); reason: 'we implicitly assume the restriction of all contracts to those which are individually rational for the principal, i.e. Σ α_i ≤ 1' (p. 33)
--   - encoding: max over contracts and their equilibria (Definition 5.1) → real sSup of the set of values; reason: the set contains u_P(0, ∅) = 0 and is bounded above, so sSup is the maximum whenever it exists
--   - encoding: agents A = [n], actions T with disjoint action sets T_i → Fin n agents, Fin m actions and an owner map (T_i = owner⁻¹(i)); reason: every finite instance is a relabelling of one with numbered agents and actions; the owner fibres are exactly disjoint action sets
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Theorem B.8, p. 35

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_50.hex_c4.Def_EqualPay_BEST
import Definitions.hex_fa.hex_b5.Def_EqualPay_QueryAlg

set_option autoImplicit false

namespace EqualPay

/-- **Theorem B.8** (arXiv:2601.15478v2, p. 35). Fix any BEST objective `φ`. When `f` is XOS, any (possibly
randomized) algorithm that makes only polynomially many demand queries achieves an (expected) approximation ratio
of at least `Ω(m^{1/10})` to `φ` over unconstrained contracts, `m` the total number of actions; the same lower bound
applies to equal-pay contracts.

**Formalization Note** As Theorem 4.2, with `φ` in place of the profit, contracts restricted to `Σα ≤ 1`
(Appendix B, p. 33), and the bound `E[value] · ⌊m^{1/10}⌋ ≤ 8 · OPT^φ` for every `m ≥ m₀(φ, d)`. -/
theorem theorem_B_8 (φ : Objective) (hφ : φ.IsBEST) :
    ∀ d : ℕ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∃ n : ℕ,
      ∀ (A : QueryAlg n m) (σ : DemandRule m), σ.IsValid →
        (∀ I : Instance n m, I.IsValid → A.QueriesAtMost σ I ((n + m) ^ d)) →
        ∃ I : Instance n m, I.IsValid ∧ IsXOS I.f ∧
          expectedOut (queryRun A σ I ((n + m) ^ d + 1) []) (I.outValuePhi (φ.val I)) *
              ⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ ≤ 8 * I.OPTphiUnc (φ.val I) ∧
          expectedOut (queryRun A σ I ((n + m) ^ d + 1) []) (I.outValuePhi (φ.val I)) *
              ⌊(m : ℝ) ^ ((1 : ℝ) / 10)⌋₊ ≤ 8 * I.OPTphiEq (φ.val I) := by sorry

end EqualPay

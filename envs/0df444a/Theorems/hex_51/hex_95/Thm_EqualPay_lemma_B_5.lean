-- Prove2me | Theorems.hex_51.hex_95.Thm_EqualPay_lemma_B_5
-- name    : EqualPay.lemma_B_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:01.936356+00:00
-- url     : https://prove2.me/theorems/5195f79d-31d7-5ef0-8ae2-b358cfd42768
-- title:
--   Lemma B.5 — reduction to no-large-agent or single-agent equal-pay pairs for GS f and BEST φ, losing ϕ/36
-- statement:
--   For every instance with GS $f$, every BEST objective $\varphi$ on it, every equal-pay Appendix B contract $\alpha^\star$, every $S^\star\in NE(\alpha^\star)$ and every $0\le\phi\le1$ there are an equal-pay Appendix B contract $\alpha'$ and $S'\in NE(\alpha')$ with $\varphi(\alpha',S')\ge\frac\phi{36}\varphi(\alpha^\star,S^\star)$ and either $f(S'_i)\le\phi f(S')$ for all $i$, or $\alpha'_i=0$ and $S'_i=\emptyset$ for all but one $i$.
--
--   Differences from the source:
--   - reading: 'α⋆ … such that Σ_{i∈A} α_i ≤ 1' → Σ α⋆_i ≤ 1; reason: the printed α is α⋆, the only contract in the hypothesis
--   - reading: (2) α'_i = 0 and S_i = ∅ for all but one i → α'_i = 0 and S'_i = ∅; reason: the printed S is S' (the conclusion's profile)
--   - reading: contracts of Appendix B → Appendix B contracts α ∈ [0,1]^A with Σ_i α_i ≤ 1 (IsIRContract); reason: 'we implicitly assume the restriction of all contracts to those which are individually rational for the principal, i.e. Σ α_i ≤ 1' (p. 33)
--   - generalization: φ a BEST objective (Definitions B.1, B.2: BEST on every instance, computed by a polynomial-time value-oracle algorithm) → φ any real function of (α, S) that is BEST on the given instance; reason: the statement concerns one instance; every BEST objective restricts to one that is BEST on it
--   - encoding: agents A = [n], actions T with disjoint action sets T_i → Fin n agents, Fin m actions and an owner map (T_i = owner⁻¹(i)); reason: every finite instance is a relabelling of one with numbered agents and actions; the owner fibres are exactly disjoint action sets
-- source:
--   Michal Feldman, Yoav Gal-Tzur, Tomasz Ponitka, Maya Schlesinger, Equal-Pay Contracts, arXiv:2601.15478v2, Lemma B.5, p. 34

import Mathlib
import Definitions.hex_e7.hex_c4.Def_EqualPay_Model
import Definitions.hex_29.hex_43.Def_EqualPay_RewardClasses
import Definitions.hex_50.hex_c4.Def_EqualPay_BEST

set_option autoImplicit false

namespace EqualPay

/-- **Lemma B.5** (arXiv:2601.15478v2, p. 34). Let `f` be gross substitutes, `α⋆` an equal-pay contract with
`Σ_i α⋆_i ≤ 1` and `S⋆` an equilibrium of `α⋆`. For any `0 ≤ ϕ ≤ 1` there exist an equal-pay contract `α'` and an
equilibrium `S'` of `α'` with `φ(α', S') ≥ (ϕ/36) φ(α⋆, S⋆)` and (1) `f(S'_i) ≤ ϕ f(S')` for all `i` (no large agent),
or (2) `α'_i = 0` and `S'_i = ∅` for all but one `i` (single agent).

**Formalization Note** `φ` is any BEST objective on the instance (Appendix B contracts, `Σα ≤ 1`); the printed
`Σ_{i ∈ A} α_i ≤ 1` is the condition on `α⋆`. The output contract is also an Appendix B contract. -/
theorem lemma_B_5 {n m : ℕ} (I : Instance n m) (hI : I.IsValid) (hgs : IsGrossSubstitutes I.f)
    (φ : (Fin n → ℝ) → Finset (Fin m) → ℝ) (hφ : I.IsBESTOn φ)
    (αs : Fin n → ℝ) (hαs : IsIRContract αs) (heq : IsEqualPay αs) (Ss : Finset (Fin m)) (hSs : I.IsNE αs Ss)
    (ϕ : ℝ) (hϕ₀ : 0 ≤ ϕ) (hϕ₁ : ϕ ≤ 1) :
    ∃ (α' : Fin n → ℝ) (S' : Finset (Fin m)), IsIRContract α' ∧ IsEqualPay α' ∧ I.IsNE α' S' ∧
      ϕ / 36 * φ αs Ss ≤ φ α' S' ∧
      ((∀ i, I.f (I.part S' i) ≤ ϕ * I.f S') ∨ (∃ i₀, ∀ i, i ≠ i₀ → α' i = 0 ∧ I.part S' i = ∅)) := by sorry

end EqualPay

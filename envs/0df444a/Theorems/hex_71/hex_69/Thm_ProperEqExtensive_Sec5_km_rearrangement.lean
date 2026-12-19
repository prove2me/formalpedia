-- Prove2me | Theorems.hex_71.hex_69.Thm_ProperEqExtensive_Sec5_km_rearrangement
-- name    : ProperEqExtensive.Sec5.km_rearrangement
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T03:58:42.320088+00:00
-- url     : https://prove2.me/theorems/7169ae76-f473-5152-9682-ac8ef0f71dcd
-- title:
--   KM proper orderings maximize geometric-perturbation utility
-- statement:
--   This is the rearrangement principle behind Kohlberg–Mertens (KM) proper best responses, which underlies the potential argument used for the PLS clause, Theorem 5.7(3).
--
--   Let $A$ be a finite set of $m$ actions with utilities $u:A\to\mathbb R$, and let $0<\epsilon<1$. A *ranking* is a bijection $\rho:A\to\{0,\dots,m-1\}$. It induces the unnormalized perturbed weights $w_\rho(a)=\epsilon^{\rho(a)}$, so that lower rank means more weight. Call $\rho$ *consistent with $u$* if $u(b)<u(a)$ implies $\rho(a)<\rho(b)$: strictly better actions get strictly more weight, as in the KM condition $u(b)<u(a)\Rightarrow x(b)\le\epsilon\,x(a)$.
--
--   **Claim.** If $\rho$ is consistent with $u$, then for every ranking $\rho'$,
--
--   $$
--   \sum_{a\in A}\epsilon^{\rho'(a)}u(a)\ \le\ \sum_{a\in A}\epsilon^{\rho(a)}u(a).
--   $$
--
--   The inequality is strict whenever $\rho'$ ranks some action $a$ strictly behind an action $b$ with $u(b)<u(a)$.
--
--   Among all geometric perturbations with ratio $\epsilon$, a KM-consistent ordering is therefore exactly the one that maximizes expected utility. A player who switches from an inconsistent ordering to a KM best response strictly gains, and in a potential game the potential then strictly increases. This monotonicity drives local-search (PLS) arguments for proper equilibria in potential games.
--
--   **Formalization Note** The weights are not normalized. Normalization divides both sides by the same constant $\sum_{k<m}\epsilon^k$, so the claim is unchanged.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), Definition 2.3 (KM proper best response) and Theorem 5.7(3) via the potential argument of Anagnostides et al. (2025).

import Mathlib

namespace ProperEqExtensive.Sec5

theorem km_rearrangement {α : Type} [Fintype α] (u : α → ℝ)
    (ρ ρ' : α ≃ Fin (Fintype.card α)) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hρ : ∀ a b, u b < u a → ρ a < ρ b) :
    ∑ a, ε ^ (ρ' a : ℕ) * u a ≤ ∑ a, ε ^ (ρ a : ℕ) * u a ∧
      ((∃ a b, u b < u a ∧ ρ' b < ρ' a) →
        ∑ a, ε ^ (ρ' a : ℕ) * u a < ∑ a, ε ^ (ρ a : ℕ) * u a) := by sorry

end ProperEqExtensive.Sec5

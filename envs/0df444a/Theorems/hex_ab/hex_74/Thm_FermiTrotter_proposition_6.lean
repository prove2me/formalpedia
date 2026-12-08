-- Prove2me | Theorems.hex_ab.hex_74.Thm_FermiTrotter_proposition_6
-- name    : FermiTrotter.proposition_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:38:30.992177+00:00
-- url     : https://prove2.me/theorems/ab74e1ef-ad9a-527d-bbc5-635a111266e2
-- title:
--   Proposition 6 — transition amplitude versus expectation
-- statement:
--   For every number-preserving $X$ and $0\le\eta\le n$:
--   1. if $X$ is Hermitian, $\max_{|\psi_\eta\rangle,|\varphi_\eta\rangle}|\langle\varphi_\eta|X|\psi_\eta\rangle|=\max_{|\psi_\eta\rangle}|\langle\psi_\eta|X|\psi_\eta\rangle|$;
--   2. $\max_{|\psi_\eta\rangle,|\varphi_\eta\rangle}|\langle\varphi_\eta|X|\psi_\eta\rangle|=\max_{|\psi_\eta\rangle}\sqrt{\langle\psi_\eta|X^\dagger X|\psi_\eta\rangle}$, and $\|X^\dagger X\|_\eta=\|X\|_\eta^2$;
--   3. $\max_{|\psi_\eta\rangle}|\langle\psi_\eta|X|\psi_\eta\rangle|\le\|X\|_\eta\le2\max_{|\psi_\eta\rangle}|\langle\psi_\eta|X|\psi_\eta\rangle|$.
--
--   Differences from the source:
--   - encoding: max over the η-electron manifold (Eq. (33)) → real supremum ⨆ over the unit vectors of the η-electron subspace; reason: bounded and attained on the compact unit sphere when 0 ≤ η ≤ n, so it is the same maximum
--   - encoding: √⟨ψ_η|X†X|ψ_η⟩ → Real.sqrt of the real part of ⟪ψ, X†X ψ⟫; reason: ⟨ψ|X†X|ψ⟩ = ‖Xψ‖² is real and nonnegative
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Proposition 6 (p. 14)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Proposition 6** (transition amplitude and expectation, p. 14). For every number-preserving
`X` and `0 ≤ η ≤ n`:
1. `max_{|ψ_η⟩,|φ_η⟩} |⟨φ_η|X|ψ_η⟩| = max_{|ψ_η⟩} |⟨ψ_η|X|ψ_η⟩|` if `X` is Hermitian;
2. `max_{|ψ_η⟩,|φ_η⟩} |⟨φ_η|X|ψ_η⟩| = max_{|ψ_η⟩} √⟨ψ_η|X†X|ψ_η⟩`, equivalently
   `‖X†X‖_η = ‖X‖_η²`;
3. `max_{|ψ_η⟩} |⟨ψ_η|X|ψ_η⟩| ≤ max_{|ψ_η⟩,|φ_η⟩} |⟨φ_η|X|ψ_η⟩| ≤ 2 max_{|ψ_η⟩} |⟨ψ_η|X|ψ_η⟩|`. -/
theorem proposition_6 (n η : ℕ) (hη : η ≤ n) (X : Op n) (hX : IsNumberPreserving X) :
    (X.IsHermitian → seminorm η X = expectMax η X) ∧
    (seminorm η X = ⨆ ψ : etaStates n η, Real.sqrt (⟪ψ.1, act (Xᴴ * X) ψ.1⟫_ℂ).re ∧
      seminorm η (Xᴴ * X) = seminorm η X ^ 2) ∧
    (expectMax η X ≤ seminorm η X ∧ seminorm η X ≤ 2 * expectMax η X) := by sorry

end FermiTrotter

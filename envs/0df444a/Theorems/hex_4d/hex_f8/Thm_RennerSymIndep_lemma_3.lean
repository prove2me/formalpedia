-- Prove2me | Theorems.hex_4d.hex_f8.Thm_RennerSymIndep_lemma_3
-- name    : RennerSymIndep.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:46:25.28096+00:00
-- url     : https://prove2.me/theorems/4df8326d-1ff7-5b0d-b9b3-4624ea2eff8d
-- title:
--   Lemma 3: $\|\int(\rho_\tau-P_\tau\rho_\tau P_\tau)d\tau\|_1\le3\|\int(\mathrm{id}-P_\tau)\rho_\tau d\tau\|_1$ (gentle-measurement variant)
-- statement:
--   Let $(\rho_\tau)_{\tau\in\mathcal T}$ be a family of nonnegative (positive semidefinite) operators on a finite-dimensional Hilbert space $\mathcal H=\mathbb C^J$ and $(P_\tau)_{\tau\in\mathcal T}$ a family of (orthogonal) projectors on $\mathcal H$. Then, for any measure $d\tau$ on the measurable space $\mathcal T$ for which the two integrals below exist,
--   $$\Big\|\int(\rho_\tau-P_\tau\rho_\tau P_\tau)\,d\tau\Big\|_1\le3\,\Big\|\int(\mathrm{id}-P_\tau)\rho_\tau\,d\tau\Big\|_1 .$$
--
--   Differences from the source:
--   - reading: projectors P_τ → orthogonal projectors: P_τ Hermitian and P_τ² = P_τ; reason: the proof (p. 6) uses that (id − P_τ)ρ_τ(id − P_τ) is nonnegative, which needs P_τ = P_τ†; 'projector' is the orthogonal projector throughout the paper
--   - encoding: the integrals ∫(ρ_τ − P_τρ_τP_τ)dτ and ∫(id − P_τ)ρ_τ dτ, presupposed to exist → premises: both integrands are integrable (MatIntegrable); reason: excludes only families for which a printed integral is undefined (in Lean it would silently be 0); the third integrand of the proof, (id − P)ρ(id − P), is a linear combination of these two and their adjoints
--   - encoding: a Hilbert space H (finite-dimensional by the standing assumption of Appendix A, p. 5) → ℂ^J for a finite type J; reason: unitary isomorphism; the lemma is applied with H^{⊗n} = ℂ^{I^n}
--   - encoding: operator-valued integral ∫ … dμ → matIntegral, the entrywise Bochner integral, with MatIntegrable (every entry integrable); reason: on the finite-dimensional space of matrices this is the Bochner integral of the operator-valued function for any norm; integrability is entrywise integrability
-- source:
--   arXiv:quant-ph/0703069v1, Lemma 3, p. 6

import Mathlib
import Definitions.hex_13.hex_7a.Def_RennerSymIndep_Operators

set_option autoImplicit false

open scoped Matrix ComplexOrder
open MeasureTheory

namespace RennerSymIndep

/-- Lemma 3 (arXiv:quant-ph/0703069v1, p. 6), a variant of the gentle measurement lemma. Let
`(ρ_τ)_{τ ∈ T}` be positive semidefinite operators and `(P_τ)_{τ ∈ T}` (orthogonal) projectors on a
finite-dimensional Hilbert space `ℂ^J`, and let `μ` be any measure on `T` for which the two integrals
of the statement exist (their integrands are integrable). Then
`‖∫ (ρ_τ − P_τ ρ_τ P_τ) dτ‖₁ ≤ 3 ‖∫ (id − P_τ) ρ_τ dτ‖₁`. -/
theorem lemma_3 {J T : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace T]
    (μ : Measure T) (ρ P : T → Matrix J J ℂ)
    (hρ : ∀ τ, (ρ τ).PosSemidef) (hP : ∀ τ, (P τ).IsHermitian ∧ P τ * P τ = P τ)
    (hint₁ : MatIntegrable μ fun τ => ρ τ - P τ * ρ τ * P τ)
    (hint₂ : MatIntegrable μ fun τ => (1 - P τ) * ρ τ) :
    traceNorm (matIntegral μ fun τ => ρ τ - P τ * ρ τ * P τ) ≤
      3 * traceNorm (matIntegral μ fun τ => (1 - P τ) * ρ τ) := by sorry

end RennerSymIndep

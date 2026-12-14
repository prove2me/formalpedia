-- Prove2me | Theorems.hex_c5.hex_95.Thm_EisertEntQIT_Transformations_proposition_3_4
-- name    : EisertEntQIT.Transformations.proposition_3_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:11:23.226899+00:00
-- url     : https://prove2.me/theorems/c59511e3-c56d-5a2a-a3c4-86a3d78dd63f
-- title:
--   Proposition 3.4 — range[E(|ψ_i⟩⟨ψ_i|)] ⊂ range[ρ] for every LOCC E with E(σ) = ρ and every pure decomposition of σ
-- statement:
--   Let $\sigma,\rho\in\mathcal S(\mathcal H)$ with $\sigma\to\rho$ under LOCC. Then for any LOCC operation $\mathcal E$ with $\mathcal E(\sigma)=\rho$ and any decomposition $\sigma=\sum_{i=1}^n\mu_i|\psi_i\rangle\langle\psi_i|$ of $\sigma$ in terms of pure states, $\mathrm{range}[\mathcal E(|\psi_i\rangle\langle\psi_i|)]\subset\mathrm{range}[\rho]$ for all $i=1,\dots,n$ (Eq. (3.26)).
--
--   Differences from the source:
--   - encoding: a decomposition Σ_i μ_i|ψ_i⟩⟨ψ_i| of a state in terms of pure states → IsPureDecomp: finitely many unit vectors, weights μ_i > 0 summing to 1; reason: finite decompositions in finite dimension; a zero-weight term is not part of a decomposition
--   - encoding: range[X] → LinearMap.range (Matrix.toLin' X) as a subspace of ℂ^{N×N}; reason: Lean convention; the same subspace
--   - reading: LOCC operations: "any number of rounds of performing measurements and communicating the results" (p. 14) → published WildeQIT.EntManip.IsLOCC: finite compositions of one-way rounds in either direction, arbitrary finite-dimensional intermediate local systems, trace preserving; reason: each LOCC protocol of the book has finitely many rounds; the book gives no formal definition (PDF 23-24)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 3.4, p. 60

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Proposition 3.4** (Eisert, arXiv:quant-ph/0610253v1, p. 60, PDF 70). Let `σ, ρ ∈ S(H)` with
`σ → ρ` under LOCC. Then for any LOCC operation `E` with `E(σ) = ρ` and any decomposition
`σ = Σ_{i=1}^n μ_i |ψ_i⟩⟨ψ_i|` of `σ` in terms of pure states,
`range[E(|ψ_i⟩⟨ψ_i|)] ⊂ range[ρ]` for all `i = 1, …, n` (Eq. (3.26)). -/
theorem proposition_3_4 {N : ℕ} (σ ρ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (hσ : IsDensityMatrix σ) (hρ : IsDensityMatrix ρ) (hσρ : LOCCReach σ ρ)
    (E : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ → Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (hE : WildeQIT.EntManip.IsLOCC E) (hEσ : E σ = ρ)
    (n : ℕ) (μ : Fin n → ℝ) (ψ : Fin n → EuclideanSpace ℂ (Fin N × Fin N))
    (hdec : IsPureDecomp σ μ ψ) :
    ∀ i, LinearMap.range (Matrix.toLin' (E (pureDensity (ψ i)))) ≤
      LinearMap.range (Matrix.toLin' ρ) := by sorry

end EisertEntQIT.Transformations

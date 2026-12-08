-- Prove2me | Theorems.hex_9d.hex_48.Thm_EisertEntQIT_Transformations_proposition_3_6
-- name    : EisertEntQIT.Transformations.proposition_3_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:10:46.515485+00:00
-- url     : https://prove2.me/theorems/9d482a23-1508-5dcf-a4f5-d6c3a926e766
-- title:
--   Proposition 3.6 — the E_k conditions of a decomposition of σ transfer to a decomposition of ρ when σ → ρ under LOCC
-- statement:
--   Let $\sigma,\rho\in\mathcal S(\mathcal H)$ with $\sigma\to\rho$ under LOCC, let $|\psi\rangle\in\mathcal H$ be a unit vector and $\sigma=\sum_{i=1}^n\mu_i|\psi_i\rangle\langle\psi_i|$ a decomposition of $\sigma$ in terms of pure states with $\sum_i\mu_iE_k(|\psi_i\rangle)\le E_k(|\psi\rangle)$ for all $k=1,\dots,N$ (Eq. (3.28)). Then there is a decomposition $\rho=\sum_{j=1}^m\eta_j|\varphi_j\rangle\langle\varphi_j|$ of $\rho$ in terms of pure states with $\sum_j\eta_jE_k(|\varphi_j\rangle)\le E_k(|\psi\rangle)$ for $k=1,\dots,N$ (Eq. (3.29)).
--
--   Differences from the source:
--   - encoding: |ψ⟩ ∈ H → a unit vector ψ; reason: |ψ⟩ is a state vector (the comparison pure state of Eq. (3.28)); E_k(|ψ⟩) uses the reduced state of |ψ⟩⟨ψ|
--   - encoding: a decomposition Σ_i μ_i|ψ_i⟩⟨ψ_i| of a state in terms of pure states → IsPureDecomp: finitely many unit vectors, weights μ_i > 0 summing to 1; reason: finite decompositions in finite dimension; a zero-weight term is not part of a decomposition
--   - reading: LOCC operations: "any number of rounds of performing measurements and communicating the results" (p. 14) → published WildeQIT.EntManip.IsLOCC: finite compositions of one-way rounds in either direction, arbitrary finite-dimensional intermediate local systems, trace preserving; reason: each LOCC protocol of the book has finitely many rounds; the book gives no formal definition (PDF 23-24)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 3.6, p. 60

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Proposition 3.6** (Eisert, arXiv:quant-ph/0610253v1, pp. 60-61, PDF 70-71). Let `σ, ρ ∈ S(H)`
with `σ → ρ` under LOCC, let `|ψ⟩ ∈ H` and let `σ = Σ_{i=1}^n μ_i |ψ_i⟩⟨ψ_i|` be a decomposition
of `σ` in terms of pure states with `Σ_i μ_i E_k(|ψ_i⟩) ≤ E_k(|ψ⟩)` for all `k = 1, …, N`
(Eq. (3.28)). Then there is a decomposition `ρ = Σ_{j=1}^m η_j |φ_j⟩⟨φ_j|` of `ρ` in terms of
pure states with `Σ_j η_j E_k(|φ_j⟩) ≤ E_k(|ψ⟩)` for `k = 1, …, N` (Eq. (3.29)). -/
theorem proposition_3_6 {N : ℕ} (σ ρ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ)
    (hσ : IsDensityMatrix σ) (hρ : IsDensityMatrix ρ) (hσρ : LOCCReach σ ρ)
    (ψ : EuclideanSpace ℂ (Fin N × Fin N)) (hψ : ‖ψ‖ = 1)
    (n : ℕ) (μ : Fin n → ℝ) (ψs : Fin n → EuclideanSpace ℂ (Fin N × Fin N))
    (hdec : IsPureDecomp σ μ ψs)
    (hE : ∀ k : ℕ, 1 ≤ k → k ≤ N → ∑ i, μ i * Ek (ψs i) k ≤ Ek ψ k) :
    ∃ (m : ℕ) (η : Fin m → ℝ) (φ : Fin m → EuclideanSpace ℂ (Fin N × Fin N)),
      IsPureDecomp ρ η φ ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N → ∑ j, η j * Ek (φ j) k ≤ Ek ψ k := by sorry

end EisertEntQIT.Transformations

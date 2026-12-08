-- Prove2me | Theorems.hex_ce.hex_ab.Thm_EisertEntQIT_Transformations_theorem_pjv
-- name    : EisertEntQIT.Transformations.theorem_pjv
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:10:35.494482+00:00
-- url     : https://prove2.me/theorems/ceabd935-6dcd-591e-8c30-ec344b315550
-- title:
--   Theorem (Plenio, Jonathan, Vidal) — |ψ⟩⟨ψ| → ρ under LOCC iff ρ has a pure-state decomposition with Σ μ_i E_k(φ_i) ≤ E_k(ψ)
-- statement:
--   Let $|\psi\rangle\in\mathcal H$ be a unit vector and $\rho\in\mathcal S(\mathcal H)$. For $|\varphi\rangle\in\mathcal H$ let $E_k(|\varphi\rangle)=\sum_{i=k}^N\alpha_i$, $k=1,\dots,N$, with $\alpha_1\ge\dots\ge\alpha_N$ the eigenvalues of $\mathrm{tr}_A[|\varphi\rangle\langle\varphi|]$ (Eq. (3.8)). Then $|\psi\rangle\langle\psi|\to\rho$ under LOCC if and only if there is a decomposition $\rho=\sum_i\mu_i|\varphi_i\rangle\langle\varphi_i|$ of $\rho$ in terms of pure states with $\sum_i\mu_iE_k(|\varphi_i\rangle)\le E_k(|\psi\rangle)$ for all $k=1,\dots,N$ (Eq. (3.10)).
--
--   Differences from the source:
--   - encoding: pure states in S(H) → |ψ⟩⟨ψ| = QAlgorithms.pureDensity ψ with a unit vector ψ ∈ ℂ^N ⊗ ℂ^N (index Fin N × Fin N, Alice first); reason: Lean convention; the same instances
--   - reading: "let ρ ∈ S(H) be a mixed state" → every density matrix ρ; reason: the book uses "mixed state" for an arbitrary element of S(H); for a pure ρ the criterion holds with a one-term decomposition
--   - encoding: a decomposition Σ_i μ_i|ψ_i⟩⟨ψ_i| of a state in terms of pure states → IsPureDecomp: finitely many unit vectors, weights μ_i > 0 summing to 1; reason: finite decompositions in finite dimension; a zero-weight term is not part of a decomposition
--   - reading: LOCC operations: "any number of rounds of performing measurements and communicating the results" (p. 14) → published WildeQIT.EntManip.IsLOCC: finite compositions of one-way rounds in either direction, arbitrary finite-dimensional intermediate local systems, trace preserving; reason: each LOCC protocol of the book has finitely many rounds; the book gives no formal definition (PDF 23-24)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Theorem (Plenio, Jonathan, Vidal), p. 57

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Theorem (Plenio, Jonathan, Vidal)** (Eisert, arXiv:quant-ph/0610253v1, p. 57, PDF 67; quoted
from Refs. [43, 45]). Let `|ψ⟩ ∈ H` be a unit vector and `ρ ∈ S(H)`. With
`E_k(|φ⟩) = Σ_{i=k}^N α_i` (Eq. (3.8)), `|ψ⟩⟨ψ| → ρ` under LOCC if and only if there is a
decomposition `ρ = Σ_i μ_i |φ_i⟩⟨φ_i|` of `ρ` in terms of pure states with
`Σ_i μ_i E_k(|φ_i⟩) ≤ E_k(|ψ⟩)` for all `k = 1, …, N` (Eq. (3.10)). -/
theorem theorem_pjv {N : ℕ} (ψ : EuclideanSpace ℂ (Fin N × Fin N)) (hψ : ‖ψ‖ = 1)
    (ρ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℂ) (hρ : IsDensityMatrix ρ) :
    LOCCReach (pureDensity ψ) ρ ↔
      ∃ (m : ℕ) (μ : Fin m → ℝ) (φ : Fin m → EuclideanSpace ℂ (Fin N × Fin N)),
        IsPureDecomp ρ μ φ ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N → ∑ i, μ i * Ek (φ i) k ≤ Ek ψ k := by sorry

end EisertEntQIT.Transformations

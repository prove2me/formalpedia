-- Prove2me | Theorems.hex_81.hex_7c.Thm_EisertEntQIT_Transformations_theorem_nielsen
-- name    : EisertEntQIT.Transformations.theorem_nielsen
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:10:36.093414+00:00
-- url     : https://prove2.me/theorems/817cc27a-596f-56e7-89a5-4160d99893dc
-- title:
--   Theorem (Nielsen) — |ψ⟩⟨ψ| → |φ⟩⟨φ| under LOCC iff tr_A[|ψ⟩⟨ψ|] ≺ tr_A[|φ⟩⟨φ|]
-- statement:
--   Let $\mathcal H=\mathcal H_A\otimes\mathcal H_B$ with $\dim\mathcal H_A=\dim\mathcal H_B=N$ and let $\sigma=|\psi\rangle\langle\psi|$, $\rho=|\varphi\rangle\langle\varphi|$ be pure states. Then $\sigma\to\rho$ under LOCC if and only if $\sum_{i=1}^k\alpha_i\le\sum_{i=1}^k\beta_i$ for all $k=1,\dots,N$, where $\alpha_1\ge\dots\ge\alpha_N$ and $\beta_1\ge\dots\ge\beta_N$ are the eigenvalues of $\mathrm{tr}_A[\sigma]$ and $\mathrm{tr}_A[\rho]$ (Eq. (3.3)).
--
--   Differences from the source:
--   - encoding: pure states in S(H) → |ψ⟩⟨ψ| = QAlgorithms.pureDensity ψ with a unit vector ψ ∈ ℂ^N ⊗ ℂ^N (index Fin N × Fin N, Alice first); reason: Lean convention; the same instances
--   - reading: LOCC operations: "any number of rounds of performing measurements and communicating the results" (p. 14) → published WildeQIT.EntManip.IsLOCC: finite compositions of one-way rounds in either direction, arbitrary finite-dimensional intermediate local systems, trace preserving; reason: each LOCC protocol of the book has finitely many rounds; the book gives no formal definition (PDF 23-24)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Theorem (Nielsen), p. 56

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Theorem (Nielsen)** (Eisert, arXiv:quant-ph/0610253v1, p. 56, PDF 66; quoted from Ref. [42]).
Let `H = H_A ⊗ H_B` with `dim H_A = dim H_B = N` and let `σ = |ψ⟩⟨ψ|`, `ρ = |φ⟩⟨φ|` be pure states.
Then `σ → ρ` under LOCC if and only if `Σ_{i=1}^k α_i ≤ Σ_{i=1}^k β_i` for all `k = 1, …, N`, where
`α_1 ≥ … ≥ α_N` and `β_1 ≥ … ≥ β_N` are the eigenvalues of `tr_A[σ]` and `tr_A[ρ]`
(Eq. (3.3); `tr_A[σ] ≺ tr_A[ρ]`, Eq. (3.4)). -/
theorem theorem_nielsen {N : ℕ} (ψ φ : EuclideanSpace ℂ (Fin N × Fin N))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    LOCCReach (pureDensity ψ) (pureDensity φ) ↔
      Majorized (traceLeft (pureDensity ψ)) (traceLeft (pureDensity φ)) := by sorry

end EisertEntQIT.Transformations

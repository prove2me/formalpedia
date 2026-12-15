-- Prove2me | Theorems.hex_80.hex_64.Thm_EisertEntQIT_Transformations_lemma_3_13
-- name    : EisertEntQIT.Transformations.lemma_3_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T13:11:08.316762+00:00
-- url     : https://prove2.me/theorems/8064c831-5e89-56ed-903b-3898565b6d12
-- title:
--   Lemma 3.13 — F_LOCC from a product state equals the largest eigenvalue β_1 of tr_A[|φ⟩⟨φ|]
-- statement:
--   Let $|\varphi\rangle\in\mathcal H$ be a unit vector and $|\psi\rangle=|\psi\rangle_A\otimes|\psi\rangle_B$ a product state vector. Let $\beta_1\ge\dots\ge\beta_N$ be the ordered eigenvalues of $\mathrm{tr}_A[|\varphi\rangle\langle\varphi|]$. Then $F_{\rm LOCC}(|\psi\rangle\langle\psi|,|\varphi\rangle\langle\varphi|)=\beta_1$.
--
--   Differences from the source:
--   - encoding: β_1, the first entry of the ordered list → ⨆ i, eigDesc (tr_A |φ⟩⟨φ|) i, the largest eigenvalue; reason: the ordered list is non-increasing and nonempty (N ≥ 1, since unit vectors exist), so its supremum is β_1
--   - encoding: |φ⟩ ∈ H and the product state vector |ψ⟩_A ⊗ |ψ⟩_B → a unit vector φ and kronVec x y with unit x, y; reason: state vectors are normalized; every unit product vector is a product of unit vectors (rescale the factors)
--   - encoding: F_LOCC, F_ELOCC defined as max over S^σ_LOCC(H), S^σ_ELOCC(H) (Eqs. (3.31), (3.65)) → sSup of the attainable values ⟨φ|ρ|φ⟩; reason: the sets are nonempty and bounded by 1; the book asserts the maximum is attained (pp. 61, 69), and then sSup is that maximum
--   - reading: LOCC operations: "any number of rounds of performing measurements and communicating the results" (p. 14) → published WildeQIT.EntManip.IsLOCC: finite compositions of one-way rounds in either direction, arbitrary finite-dimensional intermediate local systems, trace preserving; reason: each LOCC protocol of the book has finitely many rounds; the book gives no formal definition (PDF 23-24)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Lemma 3.13, p. 69

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Lemma 3.13** (Eisert, arXiv:quant-ph/0610253v1, p. 69, PDF 79). Let `|φ⟩ ∈ H` and let
`|ψ⟩ = |ψ⟩_A ⊗ |ψ⟩_B` be a product state vector. Let `β_1 ≥ … ≥ β_N` be the ordered eigenvalues
of `tr_A[|φ⟩⟨φ|]`. Then `F_LOCC(|ψ⟩⟨ψ|, |φ⟩⟨φ|) = β_1`. -/
theorem lemma_3_13 {N : ℕ} (φ : EuclideanSpace ℂ (Fin N × Fin N)) (hφ : ‖φ‖ = 1)
    (x y : EuclideanSpace ℂ (Fin N)) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    FLOCC (pureDensity (kronVec x y)) φ = ⨆ i, eigDesc (traceLeft (pureDensity φ)) i := by sorry

end EisertEntQIT.Transformations

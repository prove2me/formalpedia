-- Prove2me | Theorems.hex_d4.hex_ca.Thm_EisertEntQIT_Transformations_proposition_3_7
-- name    : EisertEntQIT.Transformations.proposition_3_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:10:47.994484+00:00
-- url     : https://prove2.me/theorems/d4ca9704-f976-5e4c-9126-8a65b86db50f
-- title:
--   Proposition 3.7 (corrected: Σα_i^ξ ≤ Σβ_i^ξ for ξ ≥ 1, reversed for 0 < ξ ≤ 1) — ELOCC implies power-sum inequalities
-- statement:
--   Let $|\psi\rangle,|\varphi\rangle\in\mathcal H$ be unit vectors and $\alpha_1,\dots,\alpha_N$, $\beta_1,\dots,\beta_N$ the eigenvalues of $\mathrm{tr}_A[|\psi\rangle\langle\psi|]$ and $\mathrm{tr}_A[|\varphi\rangle\langle\varphi|]$. If $|\psi\rangle\langle\psi|\to|\varphi\rangle\langle\varphi|$ under ELOCC, then for every $\xi>0$: $\sum_i\alpha_i^\xi\le\sum_i\beta_i^\xi$ if $\xi\ge1$, and $\sum_i\beta_i^\xi\le\sum_i\alpha_i^\xi$ if $\xi\le1$.
--
--   Differences from the source:
--   - correction: Σ_i α_i^ξ ≤ Σ_i β_i^ξ for all ξ > 0 (Eq. (3.40)) → Σ α_i^ξ ≤ Σ β_i^ξ for ξ ≥ 1 and Σ β_i^ξ ≤ Σ α_i^ξ for 0 < ξ ≤ 1; reason: the printed claim fails for ξ ∈ (0, 1): N = 2, |ψ⟩ = (|11⟩+|22⟩)/√2, |φ⟩ = |11⟩; |ψ⟩⟨ψ| → |φ⟩⟨φ| under LOCC (hence ELOCC, any catalyst), but at ξ = 1/2, Σ α_i^ξ = √2 > 1 = Σ β_i^ξ. The proof applies Σ g(α_iγ_j) ≤ Σ g(β_iγ_j) (Eq. (3.42), valid for convex g) to g(x) = x^ξ, which is convex only for ξ ≥ 1; for ξ ≤ 1 it is concave and the same argument gives the reverse inequality. See DISPROOF.md
--   - encoding: the eigenvalues α_i, β_i (unordered) → eigDesc of tr_A (ordered eigenvalues, with multiplicity); reason: power sums do not depend on the order
--   - encoding: pure states in S(H) → |ψ⟩⟨ψ| = QAlgorithms.pureDensity ψ with a unit vector ψ ∈ ℂ^N ⊗ ℂ^N (index Fin N × Fin N, Alice first); reason: Lean convention; the same instances
--   - encoding: σ → ρ under ELOCC: a Hilbert space K = K_A ⊗ K_B and a pure state ω with σ ⊗ ω → ρ ⊗ ω under LOCC (Eqs. (3.32)-(3.33)) → ELOCCReach: finite types K_A, K_B, a unit vector w, LOCCReach (σ ⊗ |w⟩⟨w|) (ρ ⊗ |w⟩⟨w|) on (H_A ⊗ K_A) ⊗ (H_B ⊗ K_B); reason: finite-dimensional catalysts, as throughout the chapter; the book's "ω ∈ S(H)" (p. 62) is read ω ∈ S(K)
--   - reading: LOCC operations: "any number of rounds of performing measurements and communicating the results" (p. 14) → published WildeQIT.EntManip.IsLOCC: finite compositions of one-way rounds in either direction, arbitrary finite-dimensional intermediate local systems, trace preserving; reason: each LOCC protocol of the book has finitely many rounds; the book gives no formal definition (PDF 23-24)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Proposition 3.7, p. 64

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Proposition 3.7, corrected** (Eisert, arXiv:quant-ph/0610253v1, p. 64, PDF 74). Let
`|ψ⟩, |φ⟩ ∈ H` be unit vectors and `α_1, …, α_N`, `β_1, …, β_N` the eigenvalues of
`tr_A[|ψ⟩⟨ψ|]` and `tr_A[|φ⟩⟨φ|]`. If `|ψ⟩⟨ψ| → |φ⟩⟨φ|` under ELOCC then, for every `ξ > 0`,
`Σ_i α_i^ξ ≤ Σ_i β_i^ξ` when `ξ ≥ 1` and `Σ_i β_i^ξ ≤ Σ_i α_i^ξ` when `ξ ≤ 1`.
(The book prints `Σ α_i^ξ ≤ Σ β_i^ξ` for all `ξ > 0` (Eq. (3.40)); its proof applies the
inequality for convex `g` to `x ↦ x^ξ`, which is convex only for `ξ ≥ 1`; for `ξ < 1` it is
concave and the inequality reverses.) -/
theorem proposition_3_7 {N : ℕ} (ψ φ : EuclideanSpace ℂ (Fin N × Fin N))
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (h : ELOCCReach (pureDensity ψ) (pureDensity φ)) :
    ∀ ξ : ℝ, 0 < ξ →
      (1 ≤ ξ → ∑ i, eigDesc (traceLeft (pureDensity ψ)) i ^ ξ ≤
        ∑ i, eigDesc (traceLeft (pureDensity φ)) i ^ ξ) ∧
      (ξ ≤ 1 → ∑ i, eigDesc (traceLeft (pureDensity φ)) i ^ ξ ≤
        ∑ i, eigDesc (traceLeft (pureDensity ψ)) i ^ ξ) := by sorry

end EisertEntQIT.Transformations

-- Prove2me | Theorems.hex_cc.hex_ec.Thm_EisertEntQIT_Transformations_lemma_3_3
-- name    : EisertEntQIT.Transformations.lemma_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:10:36.248325+00:00
-- url     : https://prove2.me/theorems/ccec439e-a188-579a-9307-cbe10d4cd2e2
-- title:
--   Lemma 3.3 — rank-two genuinely mixed states: σ → ρ under LOCC implies tr_A[χ]/tr[χ] ≺ tr_A[|φ⟩⟨φ|]
-- statement:
--   Let $\lambda\in(0,1)$, let $|\psi\rangle,|\varphi\rangle$ be unit vectors of entangled pure states and $|\eta\rangle\in\mathcal H_A$, $|\xi\rangle\in\mathcal H_B$ unit vectors with $\langle\eta|\mathrm{tr}_B[|\varphi\rangle\langle\varphi|]|\eta\rangle=\langle\xi|\mathrm{tr}_A[|\varphi\rangle\langle\varphi|]|\xi\rangle=0$. Let $\Pi=1-|\eta\rangle\langle\eta|_A\otimes|\xi\rangle\langle\xi|_B$ (Eq. (3.15)), $\chi=\Pi|\psi\rangle\langle\psi|\Pi$, $\mu=\lambda\,\mathrm{tr}[\chi]$, and $\sigma=\lambda|\psi\rangle\langle\psi|+(1-\lambda)|\eta\rangle\langle\eta|_A\otimes|\xi\rangle\langle\xi|_B$, $\rho=\mu|\varphi\rangle\langle\varphi|+(1-\mu)|\eta\rangle\langle\eta|_A\otimes|\xi\rangle\langle\xi|_B$ (Eqs. (3.13)-(3.14)). If $\sigma\to\rho$ under LOCC then $\mathrm{tr}_A[\chi]/\mathrm{tr}[\chi]\prec\mathrm{tr}_A[|\varphi\rangle\langle\varphi|]$ (Eq. (3.16)).
--
--   Differences from the source:
--   - reading: ⟨η|_B(tr_A[|φ⟩⟨φ|])|η⟩_B = 0 → ⟨ξ|tr_A[|φ⟩⟨φ|]|ξ⟩ = 0; reason: the B-side vector of the lemma is ξ (Eqs. (3.13)-(3.15)); η is Alice's vector (typo)
--   - encoding: σ, ρ mixed states of rank two → λ ∈ (0, 1); reason: since |ψ⟩ is entangled it is not proportional to |η⟩⊗|ξ⟩, so σ has rank two exactly when λ ∈ (0, 1); then tr χ ∈ (0, 1], μ ∈ (0, 1) and ρ has rank two (|φ⟩ ⊥ |η⟩⊗|ξ⟩)
--   - encoding: tr_A[χ]/tr[χ] → (tr χ)⁻¹ • tr_A χ; reason: tr χ > 0 because |ψ⟩ is entangled; no division by zero occurs
--   - encoding: pure states in S(H) → |ψ⟩⟨ψ| = QAlgorithms.pureDensity ψ with a unit vector ψ ∈ ℂ^N ⊗ ℂ^N (index Fin N × Fin N, Alice first); reason: Lean convention; the same instances
--   - reading: LOCC operations: "any number of rounds of performing measurements and communicating the results" (p. 14) → published WildeQIT.EntManip.IsLOCC: finite compositions of one-way rounds in either direction, arbitrary finite-dimensional intermediate local systems, trace preserving; reason: each LOCC protocol of the book has finitely many rounds; the book gives no formal definition (PDF 23-24)
-- source:
--   Eisert, Entanglement in Quantum Information Theory, arXiv:quant-ph/0610253v1, Lemma 3.3, p. 59

import Mathlib
import Definitions.hex_ca.hex_48.Def_EisertEntQIT_Transformations_LOCC

open scoped ComplexConjugate ComplexOrder Matrix Kronecker

namespace EisertEntQIT.Transformations

open QAlgorithms (pureDensity traceLeft traceRight IsDensityMatrix)

/-- **Lemma 3.3** (Eisert, arXiv:quant-ph/0610253v1, p. 59, PDF 69). Let
`σ = λ|ψ⟩⟨ψ| + (1 − λ)|η⟩⟨η|_A ⊗ |ξ⟩⟨ξ|_B` and `ρ = μ|φ⟩⟨φ| + (1 − μ)|η⟩⟨η|_A ⊗ |ξ⟩⟨ξ|_B`
(Eqs. (3.13)-(3.14)) be mixed states of rank two (`λ ∈ (0, 1)`), where
`⟨η|tr_B[|φ⟩⟨φ|]|η⟩ = ⟨ξ|tr_A[|φ⟩⟨φ|]|ξ⟩ = 0`, `μ = λ tr[χ]`, `χ = Π|ψ⟩⟨ψ|Π`,
`Π = 1 − |η⟩⟨η|_A ⊗ |ξ⟩⟨ξ|_B` (Eq. (3.15)), and `|ψ⟩⟨ψ|`, `|φ⟩⟨φ|` are entangled pure states.
Then `σ → ρ` under LOCC implies `tr_A[χ]/tr[χ] ≺ tr_A[|φ⟩⟨φ|]` (Eq. (3.16)). -/
theorem lemma_3_3 {N : ℕ} (t : ℝ) (ht : 0 < t ∧ t < 1)
    (ψ φ : EuclideanSpace ℂ (Fin N × Fin N)) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (hψent : ¬ IsProductVec ψ) (hφent : ¬ IsProductVec φ)
    (η ξ : EuclideanSpace ℂ (Fin N)) (hη : ‖η‖ = 1) (hξ : ‖ξ‖ = 1)
    (h1 : fidPure (traceRight (pureDensity φ)) η = 0)
    (h2 : fidPure (traceLeft (pureDensity φ)) ξ = 0) :
    let P := pureDensity (kronVec η ξ)
    let χ := (1 - P) * pureDensity ψ * (1 - P)
    let μ : ℝ := t * χ.trace.re
    LOCCReach ((t : ℂ) • pureDensity ψ + ((1 - t : ℝ) : ℂ) • P)
        ((μ : ℂ) • pureDensity φ + ((1 - μ : ℝ) : ℂ) • P) →
      Majorized ((χ.trace)⁻¹ • traceLeft χ) (traceLeft (pureDensity φ)) := by sorry

end EisertEntQIT.Transformations

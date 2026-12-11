-- Prove2me | Theorems.hex_c2.hex_e3.Thm_WitnessExpansion_lemma_12
-- name    : WitnessExpansion.lemma_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:37.944971+00:00
-- url     : https://prove2.me/theorems/c2e3fee9-d0fa-504d-9f3d-eb0a5514499c
-- title:
--   Lemma 12 — Krawtchouk-type expansion of the sector-purity generating function
-- statement:
--   For $n\ge4$ and every fixed-parity pure state $\psi$ there are real $c_j(\psi)$ with $c_0(\psi)=1$ such that $G_\psi(z)=\sum_\ell B_\ell(\psi)z^\ell=\sum_{j=0}^{\lfloor n/4\rfloor}c_j(\psi)(1+z)^{n-4j}(z(1-z)^2)^j$ (F129).
--
--   Differences from the source:
--   - reading: n-qubit fermionic system → n ≥ 4; reason: standing assumption of Section VII B (p. 13): ‘we assume n ≥ 4 in the following text’, used for Sections VII B-C and Appendix F 2-3
--   - encoding: Majorana indices 1, …, 2n; n modes as n qubits → Fin (2n) (0-based) with the published FermiCap.Gaussian.majorana; basis Fin n → Fin 2; reason: index shift and relabelling
--   - encoding: fixed-parity pure state ψ → IsFixedParityPure n ψ: ψ = |ψ⟩⟨ψ| for a unit vector and ψ Z^{⊗n} = Z^{⊗n} ψ; reason: same objects (p. 14, (F104))
--   - encoding: G_ψ(z) = Σ_ℓ B_ℓ(ψ) z^ℓ as a polynomial identity → genB n ψ in ℝ[X]; reason: same identity
-- source:
--   arXiv:2606.27105v1, Lemma 12, p. 69

import Mathlib
import Definitions.hex_1d.hex_33.Def_WitnessExpansion_Fermion

set_option autoImplicit false

open Matrix MeasureTheory Filter Topology Asymptotics
open scoped ComplexOrder Kronecker

noncomputable section

namespace WitnessExpansion

open FermiCap.Gaussian


/-- **Lemma 12** (rewrite of the generating function of Majorana sector purities),
arXiv:2606.27105v1, p. 69. For `n ≥ 4` and every fixed-parity pure state `ψ` there are real
`c_j(ψ)` with `c_0(ψ) = 1` such that
`G_ψ(z) = Σ_ℓ B_ℓ(ψ)z^ℓ = Σ_{j=0}^{⌊n/4⌋} c_j(ψ)(1+z)^{n−4j}(z(1−z)²)^j` (F129). -/
theorem lemma_12 (n : ℕ) (hn : 4 ≤ n) (ψ : Op n) (hψ : IsFixedParityPure n ψ) :
    ∃ c : ℕ → ℝ, c 0 = 1 ∧
      genB n ψ = ∑ j ∈ Finset.range (n / 4 + 1), Polynomial.C (c j) *
        (1 + Polynomial.X) ^ (n - 4 * j) * (Polynomial.X * (1 - Polynomial.X) ^ 2) ^ j := by sorry

end WitnessExpansion

-- Prove2me | Theorems.hex_d1.hex_6a.Thm_EntPurification_eq_30
-- name    : EntPurification.eq_30
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:03.132835+00:00
-- url     : https://prove2.me/theorems/d16a2c69-eec4-5adc-bddb-6d422cb95ea5
-- title:
--   Eq. (30): continuity of the quantum mutual information
-- statement:
--   For density matrices $\rho,\sigma$ on $A\otimes B$ with $\|\rho-\sigma\|_1=\mathrm{Tr}|\rho-\sigma|\le1/3$,
--   $$|I_q(\rho)-I_q(\sigma)|\le3\log d_{AB}\,\|\rho-\sigma\|_1+3\eta(\|\rho-\sigma\|_1),\qquad\eta(x)=-x\log x,$$
--   with $d_{AB}=d_Ad_B$.
--
--   Differences from the source:
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
--   - encoding: log, S, H, η (base unspecified; bits by the paper's normalization: an EPR pair has Ep = 1) → Real.logb 2, published vnEntropy and binaryEntropy in bits; reason: the paper's values (Ep = 1 on Bell states, Ic = k for k EPR pairs, C₁ = 1 − H) fix base 2
-- source:
--   arXiv:quant-ph/0202044v3, Eq. (30) (continuity of the quantum mutual information), p. 6

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Eq. (30), p. 6.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Eq. (30)** (p. 6). For density matrices `ρ, σ` on `A ⊗ B` with
`‖ρ − σ‖₁ = Tr|ρ − σ| ≤ 1/3`:
`|Iq(ρ) − Iq(σ)| ≤ 3 log d_{AB} ‖ρ − σ‖₁ + 3 η(‖ρ − σ‖₁)`, `η(x) = −x log x`. -/
theorem eq_30 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ σ : Matrix (A × B) (A × B) ℂ) (hρ : IsDensityOperator ρ) (hσ : IsDensityOperator σ)
    (ht : traceNorm (ρ - σ) ≤ 1 / 3) :
    |Iq ρ - Iq σ| ≤
      3 * Real.logb 2 ((Fintype.card A * Fintype.card B : ℕ) : ℝ) * traceNorm (ρ - σ) +
        3 * eta (traceNorm (ρ - σ)) := by sorry

end EntPurification

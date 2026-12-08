-- Prove2me | Theorems.hex_9e.hex_2b.Thm_EntPurification_eq_45
-- name    : EntPurification.eq_45
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:22:25.669603+00:00
-- url     : https://prove2.me/theorems/9e2bff75-37f9-5cf1-8a26-c15ac3deac24
-- title:
--   Eq. (45): $C_A$ of two-qubit Werner states
-- statement:
--   For the two-qubit Werner state $\rho_W=e|\Psi_0\rangle\langle\Psi_0|+\frac{1-e}3\sum_{i=1}^3|\Psi_i\rangle\langle\Psi_i|$ (Eq. (44)), $e\in[0,1]$: $C_A=1-H\big(\frac{1+2e}3\big)$ for $e\in[\frac14,1]$ and $C_A=1-H\big(\frac{2-2e}3\big)$ for $e\in[0,\frac14]$.
--
--   Differences from the source:
--   - encoding: max over Alice's measurements M_A (Eq. (36)) → CA: sSup over POVMs with finite outcome sets Fin k; reason: the set is nonempty and bounded above by log₂ 2 = 1
--   - encoding: the Bell states Ψ₁, Ψ₂, Ψ₃ of Eq. (44) (no order or phase fixed) → werner e = bellDiag with weights e, (1 − e)/3, (1 − e)/3, (1 − e)/3 on Ψᵢ = (1 ⊗ σᵢ)Ψ₀, σ₁..σ₃ = X, Y, Z; reason: Eq. (44) gives Ψ₁..Ψ₃ equal weight, so the state does not depend on their order, and a phase of Ψᵢ does not change |Ψᵢ⟩⟨Ψᵢ|
--   - encoding: finite-dimensional Hilbert spaces H_dA ⊗ H_dB, operators and vectors on them → finite index types A, B; operators Matrix (A × B) (A × B) ℂ (Kronecker order), vectors A × B → ℂ, density matrices WildeQIT.IsDensityOperator, channels Kraus-form WildeQIT.QChannel; reason: every finite-dimensional Hilbert space with a basis is ℂ^A; every TCP map has a Kraus form
--   - encoding: log, S, H, η (base unspecified; bits by the paper's normalization: an EPR pair has Ep = 1) → Real.logb 2, published vnEntropy and binaryEntropy in bits; reason: the paper's values (Ep = 1 on Bell states, Ic = k for k EPR pairs, C₁ = 1 − H) fix base 2
-- source:
--   arXiv:quant-ph/0202044v3, Eq. (45) (C_A of two-qubit Werner states), p. 9

import Mathlib
import Definitions.hex_1b.hex_82.Def_EntPurification_Measures
import Definitions.hex_ef.hex_a6.Def_EntPurification_LOq

/-!
Terhal, Horodecki, Leung, DiVincenzo, *The entanglement of purification*,
arXiv:quant-ph/0202044v3, Eq. (45), p. 9.
-/

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ENNReal

namespace EntPurification

open WildeQIT

/-- **Eq. (45)** (p. 9). For the two-qubit Werner state
`ρ_W = e |Ψ₀⟩⟨Ψ₀| + ((1 − e)/3) ∑_{i=1}^{3} |Ψᵢ⟩⟨Ψᵢ|` (Eq. (44)):
`C_A = 1 − H((1 + 2e)/3)` for `e ∈ [1/4, 1]` and `C_A = 1 − H((2 − 2e)/3)` for `e ∈ [0, 1/4]`. -/
theorem eq_45 (e : ℝ) (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    (1 / 4 ≤ e → CA (werner e) = 1 - binaryEntropy ((1 + 2 * e) / 3)) ∧
    (e ≤ 1 / 4 → CA (werner e) = 1 - binaryEntropy ((2 - 2 * e) / 3)) := by sorry

end EntPurification

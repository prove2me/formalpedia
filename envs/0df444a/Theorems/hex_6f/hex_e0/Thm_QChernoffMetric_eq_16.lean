-- Prove2me | Theorems.hex_6f.hex_e0.Thm_QChernoffMetric_eq_16
-- name    : QChernoffMetric.eq_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:54:55.266248+00:00
-- url     : https://prove2.me/theorems/6fe04b4b-ab31-5508-be9e-03163b27b961
-- title:
--   Eq. (16) — $P_e\le\tfrac12\mathrm{tr}(\rho_0^{1/2}\rho_1^{1/2})$ via the test $\tilde E_1=\{\rho_0^{1/2}-\rho_1^{1/2}<0\}$
-- statement:
--   For all $d\times d$ density matrices $\rho_0,\rho_1$ (one copy, equal priors): (i) $P_e\le\tfrac12\mathrm{tr}(\rho_0^{1/2}\rho_1^{1/2})$, $P_e$ the minimum over two-outcome POVMs of $\tfrac12[\mathrm{tr}(\rho_0E_1)+\mathrm{tr}(\rho_1E_0)]$ (Eq. (9)); (ii) with $\tilde E_1=\{\rho_0^{1/2}-\rho_1^{1/2}<0\}$ (projector onto the eigenvectors with negative eigenvalue) and $\tilde E_0=\mathbb 1-\tilde E_1=\{\rho_0^{1/2}-\rho_1^{1/2}\ge0\}$: $\mathrm{tr}(\tilde E_1\rho_0)+\mathrm{tr}(\tilde E_0\rho_1)\le\mathrm{tr}(\rho_0^{1/2}\rho_1^{1/2})$; (iii) Eq. (17): $(\rho_1^{1/2}-\rho_0^{1/2})\tilde E_1\ge0$ and $(\rho_0^{1/2}-\rho_1^{1/2})\tilde E_0\ge0$ (positive semidefinite).
--
--   Differences from the source:
--   - reading: density matrices on a Hilbert space (the inequality chain (16)-(17)) → d × d density matrices, Re of traces; reason: the paper's states are density matrices (Sec. V fixes d × d); the traces in question are real
--   - encoding: P_e = ½[tr(ρ₀E₁) + tr(ρ₁E₀)] minimized over POVMs (Eq. (9)) → helstromErr = ⨅ over two-outcome POVMs (E₀, E₁) of that expression; reason: the paper's definition; its closed form (12) is not used
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eq. (16), p. 4

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic

open Matrix
open scoped ComplexOrder

namespace QChernoffMetric

/-- **Eq. (16)** (arXiv:0708.2343v2, p. 4). For all density matrices `ρ₀, ρ₁` (one copy, equal
priors): (i) the minimal error probability satisfies `P_e ≤ ½ tr(ρ₀^{1/2} ρ₁^{1/2})`; (ii) with
`Ẽ₁ = {ρ₀^{1/2} − ρ₁^{1/2} < 0}` (spectral projector onto the negative eigenvalues) and
`Ẽ₀ = 𝟙 − Ẽ₁ = {ρ₀^{1/2} − ρ₁^{1/2} ≥ 0}`, `tr(Ẽ₁ρ₀) + tr(Ẽ₀ρ₁) ≤ tr(ρ₀^{1/2} ρ₁^{1/2})`;
(iii) Eq. (17): `(ρ₁^{1/2} − ρ₀^{1/2}) Ẽ₁ ≥ 0` and `(ρ₀^{1/2} − ρ₁^{1/2}) Ẽ₀ ≥ 0`. -/
theorem eq_16 {d : ℕ} (ρ₀ ρ₁ : Mat d) (h₀ : IsDensity ρ₀) (h₁ : IsDensity ρ₁) :
    helstromErr ρ₀ ρ₁ ≤ (1 / 2 : ℝ) * (trace (msqrt ρ₀ * msqrt ρ₁)).re ∧
    (let P : Mat d := cfc (fun x : ℝ => if x < 0 then (1 : ℝ) else 0) (msqrt ρ₀ - msqrt ρ₁)
     (trace (P * ρ₀)).re + (trace ((1 - P) * ρ₁)).re ≤ (trace (msqrt ρ₀ * msqrt ρ₁)).re ∧
     ((msqrt ρ₁ - msqrt ρ₀) * P).PosSemidef ∧ ((msqrt ρ₀ - msqrt ρ₁) * (1 - P)).PosSemidef) := by sorry

end QChernoffMetric

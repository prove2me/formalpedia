-- Prove2me | Theorems.hex_d8.hex_cf.Thm_QChernoffMetric_local_gap
-- name    : QChernoffMetric.local_gap
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:00.54613+00:00
-- url     : https://prove2.me/theorems/d8cf2a66-9d25-5ffd-b034-fe89909c4781
-- title:
--   Local protocols do not attain the quantum Chernoff bound (Secs. IV C, VIII) — some qubit pair has $D_{CC}<D_{QC}$
-- statement:
--   Protocols that perform the same (local, fixed) measurement on each copy do not achieve the quantum Chernoff bound in general: there exist (qubit) density matrices $\rho_0,\rho_1$ with $D_{CC}(\rho_0,\rho_1)<D_{QC}(\rho_0,\rho_1)$.
--
--   Differences from the source:
--   - reading: "these protocols do not achieve the quantum Chernoff bound" → ∃ qubit density matrices with D_CC < D_QC; reason: not attainable in general; the paper itself shows attainability when one state is pure (Eq. (35)); qubits are its own setting (Sec. VI)
--   - encoding: D_CC maximizes the exponent over all single-copy generalized measurements {E_b}_{b=1}^M (Eq. (32)) → QCC = infimum over all POVMs with any finite number M of outcomes (Σ M, POVM d M) of the classical coefficient; reason: the definition (32) itself; no restriction on M or to projective measurements
--   - encoding: min over s ∈ [0,1] → infimum ⨅ s ∈ [0,1] (Qchern, classicalQ); matrix powers by the Hermitian functional calculus with 0⁰ = 1; reason: footnote 3 says the min is properly an infimum; the infimum over [0,1] equals that over (0,1) whatever the 0⁰ convention
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Local protocols do not attain the quantum Chernoff bound (Secs. IV C, VIII), p. 7

import Mathlib
import Definitions.hex_69.hex_f9.Def_QChernoffMetric_Basic

open Matrix
open scoped ComplexOrder

namespace QChernoffMetric

/-- **Local protocols do not attain the quantum Chernoff bound** (Secs. IV C, VIII;
arXiv:0708.2343v2, p. 7, p. 15). There are qubit density matrices `ρ₀, ρ₁` with
`D_CC(ρ₀, ρ₁) < D_QC(ρ₀, ρ₁)`: the best error exponent of protocols that perform the same
measurement on each copy is strictly smaller than the quantum Chernoff exponent. -/
theorem local_gap : ∃ ρ₀ ρ₁ : Mat 2, IsDensity ρ₀ ∧ IsDensity ρ₁ ∧ DCC ρ₀ ρ₁ < DQC ρ₀ ρ₁ := by sorry

end QChernoffMetric

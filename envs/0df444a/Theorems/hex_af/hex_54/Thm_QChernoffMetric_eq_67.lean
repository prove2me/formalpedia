-- Prove2me | Theorems.hex_af.hex_54.Thm_QChernoffMetric_eq_67
-- name    : QChernoffMetric.eq_67
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:56:51.232413+00:00
-- url     : https://prove2.me/theorems/af54fe6c-0b77-52e6-9653-4024a278235b
-- title:
--   Eq. (67) — $C_2=\pi-2$, $C_3=\tfrac8{35}(\pi-3)$, …, $C_6$
-- statement:
--   For the normalization constant $C_d$ of the eigenvalue prior (58), defined by the simplex integral (59): $C_2=\pi-2$; $C_3=\tfrac8{35}(\pi-3)$; $C_4=(6\pi^2-29\pi+32)/6720$; $C_5=128(72\pi^2-435\pi+656)/21082276215$; $C_6=(9(480\pi^3-3747\pi^2+9352\pi)-65536)/2023466257612800$.
--
--   Differences from the source:
--   - encoding: C_d = I(1) of (59) with δ(1 − Σλⱼ) → Lebesgue integral over the chart (λ₁, …, λ_{d−1}) of the simplex; reason: the delta-function measure is this chart measure
-- source:
--   J. Calsamiglia, R. Muñoz-Tapia, Ll. Masanes, A. Acín, E. Bagan, The quantum Chernoff bound as a measure of distinguishability between density matrices: application to qubit and Gaussian states, arXiv:0708.2343v2, Eq. (67), p. 11

import Mathlib
import Definitions.hex_1f.hex_4d.Def_QChernoffMetric_Prior

namespace QChernoffMetric

/-- **Eq. (67)** (arXiv:0708.2343v2, p. 11). The normalization constant `C_d` of the eigenvalue
prior (58), defined by the simplex integral (59), has the values
`C₂ = π − 2`, `C₃ = (8/35)(π − 3)`, `C₄ = (6π² − 29π + 32)/6720`,
`C₅ = 128(72π² − 435π + 656)/21082276215`,
`C₆ = (9(480π³ − 3747π² + 9352π) − 65536)/2023466257612800`. -/
theorem eq_67 :
    Cd 2 = Real.pi - 2 ∧
    Cd 3 = 8 / 35 * (Real.pi - 3) ∧
    Cd 4 = (6 * Real.pi ^ 2 - 29 * Real.pi + 32) / 6720 ∧
    Cd 5 = 128 * (72 * Real.pi ^ 2 - 435 * Real.pi + 656) / 21082276215 ∧
    Cd 6 = (9 * (480 * Real.pi ^ 3 - 3747 * Real.pi ^ 2 + 9352 * Real.pi) - 65536) /
      2023466257612800 := by sorry

end QChernoffMetric

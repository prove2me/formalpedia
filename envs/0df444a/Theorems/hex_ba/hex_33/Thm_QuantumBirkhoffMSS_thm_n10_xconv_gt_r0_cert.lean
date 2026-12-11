-- Prove2me | Theorems.hex_ba.hex_33.Thm_QuantumBirkhoffMSS_thm_n10_xconv_gt_r0_cert
-- name    : QuantumBirkhoffMSS.thm_n10_xconv_gt_r0_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:36:49.773792+00:00
-- url     : https://prove2.me/theorems/ba337208-dfd7-544b-803f-3c0b10ca06bf
-- title:
--   Thm n10 xconv gt r0 cert: Theorem 4.11: Exact Z certificate that x_conv(I_10) > 16/5 > r_0(10,10)
-- statement:
--   Theorem 4.11: Exact Z certificate that x_conv(I_10) > 16/5 > r_0(10,10).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumBirkhoffMSS.thm_n10_xconv_gt_r0_cert` from `lean/QuantumBirkhoffMSS.lean` (`ARR-2026-4D93M3C01B8KFVAJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean#L749-L762

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem QuantumBirkhoffMSS.thm_n10_xconv_gt_r0_cert :
    ((10 : Int) * 16 * 16 - 4 * (10 - 2) * 16 * 5 - (10 - 4) * 25 < 0) ∧
    0 < evalPolyInt [1, -100, 4050, -86400, 1058400, -7620480, 31752000, -72576000, 81648000, -36288000, 3628800] 32 ∧
    0 < evalPolyInt [10, -900, 32400, -604800, 6350400, -38102400, 127008000, -217728000, 163296000, -36288000] 32 ∧
    0 < evalPolyInt [90, -7200, 226800, -3628800, 31752000, -152409600, 381024000, -435456000, 163296000] 32 ∧
    0 < evalPolyInt [720, -50400, 1360800, -18144000, 127008000, -457228800, 762048000, -435456000] 32 ∧
    0 < evalPolyInt [5040, -302400, 6804000, -72576000, 381024000, -914457600, 762048000] 32 ∧
    0 < evalPolyInt [30240, -1512000, 27216000, -217728000, 762048000, -914457600] 32 ∧
    0 < evalPolyInt [151200, -6048000, 81648000, -435456000, 762048000] 32 ∧
    0 < evalPolyInt [604800, -18144000, 163296000, -435456000] 32 ∧
    0 < evalPolyInt [1814400, -36288000, 163296000] 32 ∧
    0 < evalPolyInt [3628800, -36288000] 32 := by sorry

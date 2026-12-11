-- Prove2me | Theorems.hex_67.hex_84.Thm_QuantumBirkhoffMSS_thm_n9_xconv_gt_r0_cert
-- name    : QuantumBirkhoffMSS.thm_n9_xconv_gt_r0_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:36:43.900793+00:00
-- url     : https://prove2.me/theorems/67848c67-bbd8-5d2c-b8e7-368ae7f38dc4
-- title:
--   Thm n9 xconv gt r0 cert: Theorem 4.10: Exact Z certificate that x_conv(I_9) > 3 > r_0(9,9)
-- statement:
--   Theorem 4.10: Exact Z certificate that x_conv(I_9) > 3 > r_0(9,9).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumBirkhoffMSS.thm_n9_xconv_gt_r0_cert` from `lean/QuantumBirkhoffMSS.lean` (`ARR-2026-4D93M3C01B8KFVAJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean#L735-L747

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem QuantumBirkhoffMSS.thm_n9_xconv_gt_r0_cert :
    ((9 : Int) * 3 * 3 - 4 * (9 - 2) * 3 - (9 - 4) < 0) ∧
    0 < evalPolyInt [1, -81, 2592, -42336, 381024, -1905120, 5080320, -6531840, 3265920, -362880] 27 ∧
    0 < evalPolyInt [9, -648, 18144, -254016, 1905120, -7620480, 15240960, -13063680, 3265920] 27 ∧
    0 < evalPolyInt [72, -4536, 108864, -1270080, 7620480, -22861440, 30481920, -13063680] 27 ∧
    0 < evalPolyInt [504, -27216, 544320, -5080320, 22861440, -45722880, 30481920] 27 ∧
    0 < evalPolyInt [3024, -136080, 2177280, -15240960, 45722880, -45722880] 27 ∧
    0 < evalPolyInt [15120, -544320, 6531840, -30481920, 45722880] 27 ∧
    0 < evalPolyInt [60480, -1632960, 13063680, -30481920] 27 ∧
    0 < evalPolyInt [181440, -3265920, 13063680] 27 ∧
    0 < evalPolyInt [362880, -3265920] 27 := by sorry

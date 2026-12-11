-- Prove2me | Theorems.hex_cf.hex_c0.Thm_QuantumBirkhoffMSS_thm_n8_xconv_gt_r0_cert
-- name    : QuantumBirkhoffMSS.thm_n8_xconv_gt_r0_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:36:37.922105+00:00
-- url     : https://prove2.me/theorems/cfc0b61b-98a6-504a-bea9-21ffaab5cf66
-- title:
--   Thm n8 xconv gt r0 cert: Theorem 4.9: Exact Z certificate that x_conv(I_8) > 3 > r_0(8,8)
-- statement:
--   Theorem 4.9: Exact Z certificate that x_conv(I_8) > 3 > r_0(8,8).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumBirkhoffMSS.thm_n8_xconv_gt_r0_cert` from `lean/QuantumBirkhoffMSS.lean` (`ARR-2026-4D93M3C01B8KFVAJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean#L722-L733

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem QuantumBirkhoffMSS.thm_n8_xconv_gt_r0_cert :
    ((8 : Int) * 3 * 3 - 4 * (8 - 2) * 3 - (8 - 4) < 0) ∧
    0 < evalPolyInt [1, -64, 1568, -18816, 117600, -376320, 564480, -322560, 40320] 24 ∧
    0 < evalPolyInt [8, -448, 9408, -94080, 470400, -1128960, 1128960, -322560] 24 ∧
    0 < evalPolyInt [56, -2688, 47040, -376320, 1411200, -2257920, 1128960] 24 ∧
    0 < evalPolyInt [336, -13440, 188160, -1128960, 2822400, -2257920] 24 ∧
    0 < evalPolyInt [1680, -53760, 564480, -2257920, 2822400] 24 ∧
    0 < evalPolyInt [6720, -161280, 1128960, -2257920] 24 ∧
    0 < evalPolyInt [20160, -322560, 1128960] 24 ∧
    0 < evalPolyInt [40320, -322560] 24 := by sorry

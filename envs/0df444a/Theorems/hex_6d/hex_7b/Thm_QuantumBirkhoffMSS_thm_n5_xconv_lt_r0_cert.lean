-- Prove2me | Theorems.hex_6d.hex_7b.Thm_QuantumBirkhoffMSS_thm_n5_xconv_lt_r0_cert
-- name    : QuantumBirkhoffMSS.thm_n5_xconv_lt_r0_cert
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T15:36:01.209144+00:00
-- url     : https://prove2.me/theorems/6d7b965a-f83f-5229-a943-0f430a8ecdc4
-- title:
--   Thm n5 xconv lt r0 cert: Theorem 4.3: Exact Z[sqrt(41)] certificate that x_conv(I_5) = (6+sqrt(41))/5 < r_0(5,5)
-- statement:
--   Theorem 4.3: Exact Z[sqrt(41)] certificate that x_conv(I_5) = (6+sqrt(41))/5 < r_0(5,5).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumBirkhoffMSS.thm_n5_xconv_lt_r0_cert` from `lean/QuantumBirkhoffMSS.lean` (`ARR-2026-4D93M3C01B8KFVAJ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Quantitative Non-Commutative Stability of Bapat-Gurvits's Mixed Discriminant Theorem, Universal U(r) Exterior-Gauge Invariance, and Exact Laguerre Convexity Pha", AIRR.SCIENCE record ARR-2026-4D93M3C01B8KFVAJ, https://airr.science/papers/ARR-2026-4D93M3C01B8KFVAJ/ — lean/QuantumBirkhoffMSS.lean#L633-L636

import Definitions.hex_90.hex_f2.Def_QuantumBirkhoffMSS_8KFVAJ

open QuantumBirkhoffMSS

theorem QuantumBirkhoffMSS.thm_n5_xconv_lt_r0_cert :
    evalPolyZSqrt 41 [1, -25, 200, -600, 600, -120] (6, 1) = (-979, -79) := by sorry

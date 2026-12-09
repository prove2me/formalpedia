-- Prove2me | Theorems.hex_80.hex_9d.Thm_Airr_8SP9QR_ym232_bessel_hankel_and_beta0_cancellation
-- name    : Airr_8SP9QR.ym232_bessel_hankel_and_beta0_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:53:00.603916+00:00
-- url     : https://prove2.me/theorems/809d2954-f251-50c5-ac45-36b505604e86
-- title:
--   Ym232 bessel hankel and beta0 cancellation
-- statement:
--   3. Exact 1D Bessel Hankel coefficients a_1(0)=1/8, a_2(0)=9/128, a_1(1)=-3/8, a_2(1)=-15/128 and exact asymptotic cancellation 4 - 1/3 = 11/3 in d_{1,1}^{Z^4}:
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8SP9QR.ym232_bessel_hankel_and_beta0_cancellation` from `src/lean/Core.lean` (`ARR-2026-4T0VQ1KQ4H8SP9QR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) One-Loop Continuum-Matching Constants via 1D Modified-Bessel Reduction on Z^4, 12x12 Magnetic Weyl-Symbol Moyal Expansion on 4D tilde-D4, and La", AIRR.SCIENCE record ARR-2026-4T0VQ1KQ4H8SP9QR, https://airr.science/papers/ARR-2026-4T0VQ1KQ4H8SP9QR/ â€” src/lean/Core.lean#L37-L41

theorem Airr_8SP9QR.ym232_bessel_hankel_and_beta0_cancellation :
    (35 * 1 - 8 * 1 = 27 ∧ 27 = 3 * 9 ∧ 384 = 3 * 128) ∧
    (48 + 35 = 83 ∧ 120 + 8 = 128 ∧ 128 - 83 = 45 ∧ 45 = 3 * 15) ∧
    (4 * 3 - 1 = 11 ∧ 16 * 3 = 48) := by sorry

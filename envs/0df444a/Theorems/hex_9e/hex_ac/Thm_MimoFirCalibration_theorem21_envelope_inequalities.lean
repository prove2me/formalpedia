-- Prove2me | Theorems.hex_9e.hex_ac.Thm_MimoFirCalibration_theorem21_envelope_inequalities
-- name    : MimoFirCalibration.theorem21_envelope_inequalities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T20:55:30.860433+00:00
-- url     : https://prove2.me/theorems/9eac095a-344d-5f62-a7ae-ca73fb947e4b
-- title:
--   Theorem21 envelope inequalities: **Theorem 18 (Theorem 2.1 Sharpened Envelope & Proposition 2.7 Chernoff Inequalities).**
-- statement:
--   **Theorem 18 (Theorem 2.1 Sharpened Envelope & Proposition 2.7 Chernoff Inequalities).**
--       Certifies the exact integer inequalities used in Lemmas 2.3–2.6 (`eps_N = 2^(-9N)`, `N >= 7`)
--       and Proposition 2.7 (Chernoff-KL rate `> 1/39 > 2/81`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MimoFirCalibration.theorem21_envelope_inequalities` from `lean/MimoFirCalibration.lean` (`ARR-2026-26MRFNJPNM82XVWG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Irreducible Channel Mixing and Exponential Calibration Laws for Matrix-Polynomial and Linear-Phase MIMO FIR Filters", AIRR.SCIENCE record ARR-2026-26MRFNJPNM82XVWG, https://airr.science/papers/ARR-2026-26MRFNJPNM82XVWG/ — lean/MimoFirCalibration.lean#L1335-L1358

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem MimoFirCalibration.theorem21_envelope_inequalities :
    -- 216*e/25 < 24 (using e < 27182819/10^7), 24^3 < 2^14, 3^9 < 2^15
    (216 * 27182819 < 24 * 25 * 10000000) ∧
    (24 ^ 3 < 2 ^ 14) ∧
    (3 ^ 9 < 2 ^ 15) ∧
    -- 4*e < 11, (8+sqrt(63))/(3+sqrt(8)) < 11/4 (via 2.828^2 < 8 and 16*4*1000 < 11*5828)
    (4 * 27182819 < 11 * 10000000) ∧
    (2828 * 2828 < 8 * 1000 * 1000) ∧
    (16 * 4 * 1000 < 11 * 5828) ∧
    -- (1331/16)^2 < 2^13 and 11^5 < 2^3 * 32^3
    (1331 * 1331 < 16 * 16 * 8192) ∧
    (11 ^ 5 < 8 * 32 ^ 3) ∧
    -- Lemma 2.4 base N=7 and monotone step: 108 * 11^6 <= 2^63 and 12^6 < 512 * 11^6
    (108 * 11 ^ 6 ≤ 2 ^ 63) ∧
    (12 ^ 6 < 512 * 11 ^ 6) ∧
    -- Lemma 2.5 Neumann & correction exponents at N=7: 122 - 53*7 <= -9 and -61*7 + 370 = -57 < 0
    (122 + 9 ≤ 53 * 7) ∧
    (370 < 61 * 7) ∧
    -- Proposition 2.7 Chernoff rate > 1/39 > 2/81
    (39 * 2 < 81 * 1) := by sorry

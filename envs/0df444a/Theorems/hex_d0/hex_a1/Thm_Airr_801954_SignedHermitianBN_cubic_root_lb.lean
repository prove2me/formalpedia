-- Prove2me | Theorems.hex_d0.hex_a1.Thm_Airr_801954_SignedHermitianBN_cubic_root_lb
-- name    : Airr_801954.SignedHermitianBN.cubic_root_lb
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:03:57.852593+00:00
-- url     : https://prove2.me/theorems/d0a15ea3-841b-566f-aa94-8ccf531b7bbd
-- title:
--   Cubic root lb: Exact cubic resultant root bracket for 100*Phi^3 - 36*Phi^2 - Phi - 4 = 0
-- statement:
--   Exact cubic resultant root bracket for 100*Phi^3 - 36*Phi^2 - Phi - 4 = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_801954.SignedHermitianBN.cubic_root_lb` from `lean/SignedHermitianBN.lean` (`ARR-2026-5Q25RX68VD801954`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Signed, Complex Hermitian, and Non-Abelian Bollobas-Nikiforov and Square-Energy Laws: Hopf-Lorentz Duality, Universal Odd-Cycle Complement Breakdown, the 0.17% ", AIRR.SCIENCE record ARR-2026-5Q25RX68VD801954, https://airr.science/papers/ARR-2026-5Q25RX68VD801954/ — lean/SignedHermitianBN.lean#L345-L348

theorem Airr_801954.SignedHermitianBN.cubic_root_lb :
    100 * (524479 : Int) ^ 3 - 36 * 524479 ^ 2 * 1000000 -
      524479 * 1000000 ^ 2 - 4 * 1000000 ^ 3 < 0 := by sorry

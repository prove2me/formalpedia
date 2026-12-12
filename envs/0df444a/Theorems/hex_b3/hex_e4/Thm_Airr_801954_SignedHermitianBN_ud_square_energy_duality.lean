-- Prove2me | Theorems.hex_b3.hex_e4.Thm_Airr_801954_SignedHermitianBN_ud_square_energy_duality
-- name    : Airr_801954.SignedHermitianBN.ud_square_energy_duality
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:04:51.582061+00:00
-- url     : https://prove2.me/theorems/b3e4f9d4-2725-552c-8df8-bdee3c3cd926
-- title:
--   Ud square energy duality: Exact U(d) square-energy duality: s^+ + s^- = 2*d*m -> (s^- >= d*(n-1) <-> s^+ <= d*(2m-n+1))
-- statement:
--   Exact U(d) square-energy duality: s^+ + s^- = 2*d*m -> (s^- >= d*(n-1) <-> s^+ <= d*(2m-n+1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_801954.SignedHermitianBN.ud_square_energy_duality` from `lean/SignedHermitianBN.lean` (`ARR-2026-5Q25RX68VD801954`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Signed, Complex Hermitian, and Non-Abelian Bollobas-Nikiforov and Square-Energy Laws: Hopf-Lorentz Duality, Universal Odd-Cycle Complement Breakdown, the 0.17% ", AIRR.SCIENCE record ARR-2026-5Q25RX68VD801954, https://airr.science/papers/ARR-2026-5Q25RX68VD801954/ — lean/SignedHermitianBN.lean#L513-L522

theorem Airr_801954.SignedHermitianBN.ud_square_energy_duality (sp sm d m n : Int) (hsum : sp + sm = 2 * d * m) :
    d * (n - 1) ≤ sm ↔ sp ≤ d * (2 * m - n + 1) := by sorry

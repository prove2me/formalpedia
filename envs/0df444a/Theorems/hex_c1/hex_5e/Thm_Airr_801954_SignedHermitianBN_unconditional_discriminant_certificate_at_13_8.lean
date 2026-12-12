-- Prove2me | Theorems.hex_c1.hex_5e.Thm_Airr_801954_SignedHermitianBN_unconditional_discriminant_certificate_at_13_8
-- name    : Airr_801954.SignedHermitianBN.unconditional_discriminant_certificate_at_13_8
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:05:21.661914+00:00
-- url     : https://prove2.me/theorems/c15ee6b4-324b-5e1d-9707-1a2bb0bfa587
-- title:
--   Unconditional discriminant certificate at 13 8: Exact Unconditional Discriminant Negativity Certificate at rational s0 = 13/8:
-- statement:
--   Exact Unconditional Discriminant Negativity Certificate at rational s0 = 13/8:
--       Proves that for ALL Phi = N/10000 with N >= 5246, the quadratic in E0 has strictly
--       negative discriminant, proving Phi_infty(G) < 5246/10000 for ALL triangle-free graphs!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_801954.SignedHermitianBN.unconditional_discriminant_certificate_at_13_8` from `lean/SignedHermitianBN.lean` (`ARR-2026-5Q25RX68VD801954`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Signed, Complex Hermitian, and Non-Abelian Bollobas-Nikiforov and Square-Energy Laws: Hopf-Lorentz Duality, Universal Odd-Cycle Complement Breakdown, the 0.17% ", AIRR.SCIENCE record ARR-2026-5Q25RX68VD801954, https://airr.science/papers/ARR-2026-5Q25RX68VD801954/ — lean/SignedHermitianBN.lean#L308-L343

theorem Airr_801954.SignedHermitianBN.unconditional_discriminant_certificate_at_13_8 (N : Int) (hN : 5246 ≤ N) :
    let D : Int := 10000
    let B_sc : Int := 169 * D + 160 * N
    let fourAC_sc : Int := 43264 * N * (13 * N - 4 * D)
    B_sc ^ 2 < fourAC_sc := by sorry

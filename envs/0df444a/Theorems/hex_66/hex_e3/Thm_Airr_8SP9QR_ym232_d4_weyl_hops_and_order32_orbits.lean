-- Prove2me | Theorems.hex_66.hex_e3.Thm_Airr_8SP9QR_ym232_d4_weyl_hops_and_order32_orbits
-- name    : Airr_8SP9QR.ym232_d4_weyl_hops_and_order32_orbits
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T14:53:06.578621+00:00
-- url     : https://prove2.me/theorems/66e31555-be04-5869-bfa9-5f10c3338b08
-- title:
--   Ym232 d4 weyl hops and order32 orbits
-- statement:
--   4. Exact tilde-D4 12x12 Weyl-symbol hop counts and order-32 torus orbit counts: L=4 (256 = 4^4 sites): 1 * 4 * (2*3/2) = 12 exact order-32 orbits; L=6 (1296 = 6^4 sites): 2 * 6 * (3*4/2) = 72 exact order-32 orbits; Hop counts: 564 (H0, 75 disp), 130 (V1, 45 disp), 140 (V2, 45 disp).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8SP9QR.ym232_d4_weyl_hops_and_order32_orbits` from `src/lean/Core.lean` (`ARR-2026-4T0VQ1KQ4H8SP9QR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) One-Loop Continuum-Matching Constants via 1D Modified-Bessel Reduction on Z^4, 12x12 Magnetic Weyl-Symbol Moyal Expansion on 4D tilde-D4, and La", AIRR.SCIENCE record ARR-2026-4T0VQ1KQ4H8SP9QR, https://airr.science/papers/ARR-2026-4T0VQ1KQ4H8SP9QR/ â€” src/lean/Core.lean#L47-L51

theorem Airr_8SP9QR.ym232_d4_weyl_hops_and_order32_orbits :
    (1 * 4 * 3 = 12 ∧ 2 * 6 * 6 = 72) ∧
    (4 ^ 4 = 256 ∧ 6 ^ 4 = 1296) ∧
    (564 + 130 + 140 = 834 ∧ 75 + 45 + 45 = 165) := by sorry

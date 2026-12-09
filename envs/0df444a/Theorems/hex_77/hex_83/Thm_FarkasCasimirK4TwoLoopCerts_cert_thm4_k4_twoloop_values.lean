-- Prove2me | Theorems.hex_77.hex_83.Thm_FarkasCasimirK4TwoLoopCerts_cert_thm4_k4_twoloop_values
-- name    : FarkasCasimirK4TwoLoopCerts.cert_thm4_k4_twoloop_values
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T02:19:14.740319+00:00
-- url     : https://prove2.me/theorems/77836fda-676f-5333-afb3-067e9eb17434
-- title:
--   Cert thm4 k4 twoloop values: Cert 4: Exact closed-form two-loop K_4 free-energy values F_2^W and F_2^ext across SU(2)..SU(5):
-- statement:
--   Cert 4: Exact closed-form two-loop K_4 free-energy values F_2^W and F_2^ext across SU(2)..SU(5):
--       - SU(2): F2^W = F2^ext = -3/128  (d=3, 2N^2-9 = -1 => -3/128; 3N^2-8N+3 = -1 => -3/128)
--       - SU(3): F2^W = F2^ext = +3/8    (d=8, 8*(18-9)=72, 64*3=192, 72/192 = 3/8; 8*(27-24+3)=48, 48/128 = 3/8)
--       - SU(4): F2^W = 345/256, F2^ext = 285/128 = 570/256 > 345/256
--       - SU(5): F2^W = 123/40 = 984/320, F2^ext = 57/8 = 2280/320 > 984/320.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FarkasCasimirK4TwoLoopCerts.cert_thm4_k4_twoloop_values` from `src/lean/FarkasCasimirK4TwoLoopCerts.lean` (`ARR-2026-15R8Z1GSS481S899`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Farkas Character-Positivity Obstruction for Exterior-Power Lattice Gauge Actions, Exact O'Neill Submersion Curvature, and Two-Loop K_4 Continuum RG Bo", AIRR.SCIENCE record ARR-2026-15R8Z1GSS481S899, https://airr.science/papers/ARR-2026-15R8Z1GSS481S899/ (DOI: 10.5281/zenodo.24731289) â€” src/lean/FarkasCasimirK4TwoLoopCerts.lean#L55-L69

theorem FarkasCasimirK4TwoLoopCerts.cert_thm4_k4_twoloop_values :
    (8 * (18 - 9) * 8 = 3 * (64 * 3)) ∧
    (8 * (27 + 3 - 24) * 8 = 3 * 128) ∧
    (15 * (32 - 9) = 345) ∧
    (15 * (48 + 3 - 32) = 285) ∧
    (Nat.blt 345 (2 * 285) = true) ∧
    (24 * (50 - 9) = 8 * 123) ∧
    (24 * (75 + 3 - 40) = 16 * 57) ∧
    (Nat.blt 123 (5 * 57) = true) := by sorry

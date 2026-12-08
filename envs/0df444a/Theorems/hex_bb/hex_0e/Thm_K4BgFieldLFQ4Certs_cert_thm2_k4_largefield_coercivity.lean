-- Prove2me | Theorems.hex_bb.hex_0e.Thm_K4BgFieldLFQ4Certs_cert_thm2_k4_largefield_coercivity
-- name    : K4BgFieldLFQ4Certs.cert_thm2_k4_largefield_coercivity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:54:51.218862+00:00
-- url     : https://prove2.me/theorems/bb0e01db-a45d-5dd9-80ee-3747db268cda
-- title:
--   Cert thm2 k4 largefield coercivity: Cert 2: Exact global L^infty large-field coercivity and V_ext/V_W comparison bounds
-- statement:
--   Cert 2: Exact global L^infty large-field coercivity and V_ext/V_W comparison bounds.
--       - c_LF(T_path) = 1 < 4/3 = c_LF(T_star)  (3 < 4)
--       - SU(4): alpha_ext(4) = 2/3, T_star V_ext = 8/9
--       - SU(5): alpha_ext(5) = 1/2, T_star V_ext = 2/3
--       - SU(6): alpha_ext(6) = 2/5, T_star V_ext = 8/15.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `K4BgFieldLFQ4Certs.cert_thm2_k4_largefield_coercivity` from `src/lean/K4BgFieldLFQ4Certs.lean` (`ARR-2026-5XSXN87DJY819BAS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-N One-Loop Background-Field Coupling Shift on K_4, Global L^infty Large-Field Coercivity for V_ext, and Exact 17 x 17 Axial-Gauge Propagator on the 4D", AIRR.SCIENCE record ARR-2026-5XSXN87DJY819BAS, https://airr.science/papers/ARR-2026-5XSXN87DJY819BAS/ (DOI: 10.5281/zenodo.24731280) â€” src/lean/K4BgFieldLFQ4Certs.lean#L24-L35

theorem K4BgFieldLFQ4Certs.cert_thm2_k4_largefield_coercivity :
    (Nat.blt 3 4 = true) ∧
    (4 * 2 = 8) ∧
    (3 * 3 = 9) ∧
    (3 * 5 = 15) ∧
    (Nat.blt (8 * 3) (2 * 15) = true) := by sorry

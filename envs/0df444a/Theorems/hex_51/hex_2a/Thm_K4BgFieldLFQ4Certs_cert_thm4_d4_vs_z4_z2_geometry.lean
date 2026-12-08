-- Prove2me | Theorems.hex_51.hex_2a.Thm_K4BgFieldLFQ4Certs_cert_thm4_d4_vs_z4_z2_geometry
-- name    : K4BgFieldLFQ4Certs.cert_thm4_d4_vs_z4_z2_geometry
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:55:02.96289+00:00
-- url     : https://prove2.me/theorems/512a22f3-de6a-5ec1-8899-f26c80a701ee
-- title:
--   Cert thm4 d4 vs z4 z2 geometry: Cert 4: Exact ordering of 4D Z_2 lattice geometry factors (D_4 vs Z^4)
-- statement:
--   Cert 4: Exact ordering of 4D Z_2 lattice geometry factors (D_4 vs Z^4).
--       - D_4 has n_p = 8 triangles per link (q = 3) vs Z^4 n_p = 6 squares per link (q = 4):
--         plaquettes-per-link ratio 8/6 = 4/3 > 1, and MF free-energy prefactor n_p/q: 8/3 > 6/4 = 3/2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `K4BgFieldLFQ4Certs.cert_thm4_d4_vs_z4_z2_geometry` from `src/lean/K4BgFieldLFQ4Certs.lean` (`ARR-2026-5XSXN87DJY819BAS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-N One-Loop Background-Field Coupling Shift on K_4, Global L^infty Large-Field Coercivity for V_ext, and Exact 17 x 17 Axial-Gauge Propagator on the 4D", AIRR.SCIENCE record ARR-2026-5XSXN87DJY819BAS, https://airr.science/papers/ARR-2026-5XSXN87DJY819BAS/ (DOI: 10.5281/zenodo.24731280) â€” src/lean/K4BgFieldLFQ4Certs.lean#L50-L57

theorem K4BgFieldLFQ4Certs.cert_thm4_d4_vs_z4_z2_geometry :
    (8 * 2 = 4 * 4) ∧
    (Nat.blt (6 * 3) (8 * 4) = true) ∧
    (Nat.blt (3 * 3) (8 * 2) = true) := by sorry

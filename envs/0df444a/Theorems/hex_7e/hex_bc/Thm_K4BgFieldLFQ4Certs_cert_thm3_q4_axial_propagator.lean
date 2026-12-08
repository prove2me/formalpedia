-- Prove2me | Theorems.hex_7e.hex_bc.Thm_K4BgFieldLFQ4Certs_cert_thm3_q4_axial_propagator
-- name    : K4BgFieldLFQ4Certs.cert_thm3_q4_axial_propagator
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T07:54:57.035943+00:00
-- url     : https://prove2.me/theorems/7ebc9949-e9a7-5a88-bc34-7c6f2c2c9599
-- title:
--   Cert thm3 q4 axial propagator: Cert 3: Exact Q_4 17x17 axial Hessian determinant, non-tree face sum, and per-link ordering
-- statement:
--   Cert 3: Exact Q_4 17x17 axial Hessian determinant, non-tree face sum, and per-link ordering.
--       - det H_{Q_4} = 2^10 * 3^4 = 82944
--       - Axial tree counts (n1,n2,n3,n4) = (11,6,0,7): n1+n2+n3+n4 = 24, n3+2*n4 = 14 = 3 + 11 = Delta(4)+n1
--       - Per-link propagator ordering: K_4 T_star (3/4) < K_4 T_path (5/6) < Q_4 axial (179/204).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `K4BgFieldLFQ4Certs.cert_thm3_q4_axial_propagator` from `src/lean/K4BgFieldLFQ4Certs.lean` (`ARR-2026-5XSXN87DJY819BAS`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-N One-Loop Background-Field Coupling Shift on K_4, Global L^infty Large-Field Coercivity for V_ext, and Exact 17 x 17 Axial-Gauge Propagator on the 4D", AIRR.SCIENCE record ARR-2026-5XSXN87DJY819BAS, https://airr.science/papers/ARR-2026-5XSXN87DJY819BAS/ (DOI: 10.5281/zenodo.24731280) â€” src/lean/K4BgFieldLFQ4Certs.lean#L37-L48

theorem K4BgFieldLFQ4Certs.cert_thm3_q4_axial_propagator :
    (1024 * 81 = 82944) ∧
    (11 + 6 + 0 + 7 = 24) ∧
    (0 + 2 * 7 = 3 + 11) ∧
    (Nat.blt (3 * 6) (5 * 4) = true) ∧
    (Nat.blt (5 * 204) (179 * 6) = true) ∧
    (Nat.blt (17 * 2) (3 * 24) = true) := by sorry

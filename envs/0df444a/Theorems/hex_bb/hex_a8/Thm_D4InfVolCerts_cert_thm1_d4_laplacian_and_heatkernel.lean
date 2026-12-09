-- Prove2me | Theorems.hex_bb.hex_a8.Thm_D4InfVolCerts_cert_thm1_d4_laplacian_and_heatkernel
-- name    : D4InfVolCerts.cert_thm1_d4_laplacian_and_heatkernel
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T08:38:14.468622+00:00
-- url     : https://prove2.me/theorems/bba8f880-73f9-5e26-859b-c807f9621da7
-- title:
--   Cert thm1 d4 laplacian and heatkernel: Cert 1: Exact 4D D_4 O(k^6) isotropy consistency & large-t heat-kernel asymptotics vs Z^4
-- statement:
--   Cert 1: Exact 4D D_4 O(k^6) isotropy consistency & large-t heat-kernel asymptotics vs Z^4.
--       - 1/72 - 1/90 = 1/360  (5 - 4 = 1, 5*72 = 360, 4*90 = 360)
--       - D_4 vs Z^4 large-t coefficients: c_1: 1/2 = 2*(1/4); c_2: 1/3 > 3/32; c_3: 83/288 > 13/256.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `D4InfVolCerts.cert_thm1_d4_laplacian_and_heatkernel` from `src/lean/D4InfVolCerts.lean` (`ARR-2026-30S89CZ9HK93N800`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Infinite-Volume Four-Dimensional D_4 Lattice Yang-Mills Theory: Exact O(k^4) Rotational Isotropy, 12 x 12 Feynman-Gauge Optical-Mode Spectra, and the Exact 11/(", AIRR.SCIENCE record ARR-2026-30S89CZ9HK93N800, https://airr.science/papers/ARR-2026-30S89CZ9HK93N800/ (DOI: 10.5281/zenodo.24731198) â€” src/lean/D4InfVolCerts.lean#L9-L17

theorem D4InfVolCerts.cert_thm1_d4_laplacian_and_heatkernel :
    (5 * 72 = 360) ∧
    (4 * 90 = 360) ∧
    (Nat.blt (3 * 3) (1 * 32) = true) ∧
    (Nat.blt (13 * 288) (83 * 256) = true) := by sorry

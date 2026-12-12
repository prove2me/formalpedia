-- Prove2me | Theorems.hex_5a.hex_f7.Thm_ApollonianDescartesCaseyGeometry_pappus_arbelos_chain_all_n_tangency_and_height_law
-- name    : ApollonianDescartesCaseyGeometry.pappus_arbelos_chain_all_n_tangency_and_height_law
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T20:11:12.132019+00:00
-- url     : https://prove2.me/theorems/5af7db8f-5d9e-54df-bcaa-7160f2cfa1e5
-- title:
--   Pappus arbelos chain all n tangency and height law: **Theorem 17** (`pappus_arbelos_chain_all_n_tangency_and_height_law`):
-- statement:
--   **Theorem 17** (`pappus_arbelos_chain_all_n_tangency_and_height_law`):
--       Exact all-`n : Int` Pappus Arbelos Chain theorem for diameters `a, b`:
--       with `D_n = a^2 + a*b + b^2*n^2`, `2*D_n*r_n = a*b*(a+b)`, `2*D_n*x_n = a*(a+b)*(2*a+b)`,
--       and exact height law `y_n = 2*n*r_n`, every circle `C_n` (`n : Int`) simultaneously satisfies:
--       (i) internal tangency to the outer semicircle `((a+b)/2, 0; (a+b)/2)`;
--       (ii) external tangency to the inner left semicircle `(a/2, 0; a/2)`;
--       (iii) exact external tangency to its successor `C_{n+1}`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApollonianDescartesCaseyGeometry.pappus_arbelos_chain_all_n_tangency_and_height_law` from `lean/ApollonianDescartesCaseyGeometry.lean` (`ARR-2026-5FR549HK5X8DB8CD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Apollonian-Descartes-Soddy Sphere Packings, Mobius-Darboux-Lie Inversive Cones, and Ptolemy-Casey-Pappus-Fuss Circle Geometry", AIRR.SCIENCE record ARR-2026-5FR549HK5X8DB8CD, https://airr.science/papers/ARR-2026-5FR549HK5X8DB8CD/ — lean/ApollonianDescartesCaseyGeometry.lean#L699-L717

import Definitions.hex_01.hex_b2.Def_ApollonianDescartesCaseyGeometry_8DB8CD

open ApollonianDescartesCaseyGeometry

theorem ApollonianDescartesCaseyGeometry.pappus_arbelos_chain_all_n_tangency_and_height_law (a b n : Int) :
    let Dn := a ^ 2 + a * b + b ^ 2 * n ^ 2;
    let Dn1 := a ^ 2 + a * b + b ^ 2 * (n + 1) ^ 2;
    let Rn := a * b * (a + b);
    let Xn := a * (a + b) * (2 * a + b);
    let Yn := 2 * n * Rn;
    let Yn1 := 2 * (n + 1) * Rn;
    (Xn - Dn * (a + b)) ^ 2 + Yn ^ 2 = (Dn * (a + b) - Rn) ^ 2 ∧
    (Xn - Dn * a) ^ 2 + Yn ^ 2 = (Dn * a + Rn) ^ 2 ∧
    (Dn * Xn - Dn1 * Xn) ^ 2 + (Dn * Yn1 - Dn1 * Yn) ^ 2 = (Dn * Rn + Dn1 * Rn) ^ 2 := by sorry

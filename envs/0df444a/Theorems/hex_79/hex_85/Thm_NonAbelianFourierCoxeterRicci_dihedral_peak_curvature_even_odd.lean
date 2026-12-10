-- Prove2me | Theorems.hex_79.hex_85.Thm_NonAbelianFourierCoxeterRicci_dihedral_peak_curvature_even_odd
-- name    : NonAbelianFourierCoxeterRicci.dihedral_peak_curvature_even_odd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:54:08.748812+00:00
-- url     : https://prove2.me/theorems/7985be13-f059-5b65-9994-2926ee8e29aa
-- title:
--   Dihedral peak curvature even odd: Theorem 10 (Exact Peak Directional Curvature of `I_2(m)` for Even and Odd `m`):
-- statement:
--   Theorem 10 (Exact Peak Directional Curvature of `I_2(m)` for Even and Odd `m`):
--       At the midpoint of `I_2(m)`: for even `m = 2q` (`k = q`), `1 + 2(q-1)q/(2q) = q = m/2`;
--       for odd `m = 2q + 1` (`k = q + 1`), `1 + 2q^2/(2q+1) = (m^2 + 1)/(2m)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianFourierCoxeterRicci.dihedral_peak_curvature_even_odd` from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L127-L133

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.dihedral_peak_curvature_even_odd (q : Int) :
    ((2 * q) + 2 * (q - 1) * q = (2 * q) * q) ∧
    (2 * ((2 * q + 1) + 2 * q * q) = (2 * q + 1) * (2 * q + 1) + 1) := by sorry

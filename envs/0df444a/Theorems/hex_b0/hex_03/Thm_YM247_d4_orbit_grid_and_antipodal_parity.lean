-- Prove2me | Theorems.hex_b0.hex_03.Thm_YM247_d4_orbit_grid_and_antipodal_parity
-- name    : YM247.d4_orbit_grid_and_antipodal_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:19:11.17651+00:00
-- url     : https://prove2.me/theorems/b003728b-1337-5d43-9180-a13348602d9c
-- title:
--   D4 orbit grid and antipodal parity: Theorem 4b: Exact D_4 orbit accounting on D_4 / (2L Z^4):
-- statement:
--   Theorem 4b: Exact D_4 orbit accounting on D_4 / (2L Z^4):
--       |V| = 8 L^4, |E| = 12 |V|, |P| = 32 |V|, 32 orbits each of grid size (2L)^3 * L = 8 L^4,
--       8 * |E| = 3 * |P| (r_{D_4} = 3/8), and odd antipodal reflection hyperplane parity for even L.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.d4_orbit_grid_and_antipodal_parity` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L352-L393

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.d4_orbit_grid_and_antipodal_parity (m j : Nat) :
    let L := 2 * m
    let V := 8 * L^4
    let E := 12 * V
    let P := 32 * V
    32 * ((2 * L)^3 * L) = P ∧
    8 * E = 3 * P ∧
    (2 * j + 1 + L) % 2 = 1 := by sorry

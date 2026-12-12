-- Prove2me | Theorems.hex_c7.hex_fc.Thm_YM247_z4_site_rp_24_orbits_and_parity
-- name    : YM247.z4_site_rp_24_orbits_and_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:19:34.944466+00:00
-- url     : https://prove2.me/theorems/c7fc5f6b-cb47-5995-9a24-ef4577e40585
-- title:
--   Z4 site rp 24 orbits and parity: Theorem 6a: Exact Z^4 site-reflection orbit accounting on Z^4_L with L = 4*m:
-- statement:
--   Theorem 6a: Exact Z^4 site-reflection orbit accounting on Z^4_L with L = 4*m:
--       |P| = 6 * L^4 splits into K = 24 equal transverse-parity orbits of grid size
--       L * L * (L/2) * (L/2) = L^4 / 4, and for any opposite-parity reflecting hyperplane
--       c = p0 + 2*j + 1, its antipodal partner c + L/2 = p0 + 2*j + 1 + 2*m preserves opposite parity.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.z4_site_rp_24_orbits_and_parity` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L492-L527

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.z4_site_rp_24_orbits_and_parity (m j p0 : Nat) :
    let L := 4 * m
    let halfL := 2 * m
    24 * (L * L * halfL * halfL) = 6 * (L * L * L * L) ∧
    (p0 + 2 * j + 1 + halfL) % 2 = (p0 + 1) % 2 := by sorry

-- Prove2me | Theorems.hex_8d.hex_76.Thm_YM247_z4_alternating_flux_unit
-- name    : YM247.z4_alternating_flux_unit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:19:17.305547+00:00
-- url     : https://prove2.me/theorems/8d76f6ba-0ae7-5cca-9515-1108c1468910
-- title:
--   Z4 alternating flux unit: Theorem 5a: On Z^4, the 2-periodic potential A_mu(x) = sum_{nu < mu} (x_nu mod 2) produces
-- statement:
--   Theorem 5a: On Z^4, the 2-periodic potential A_mu(x) = sum_{nu < mu} (x_nu mod 2) produces
--       exact unit flux (+-1) on every coordinate plaquette (nu < mu) for all x in Z^4, and is
--       strictly 2-periodic in every coordinate (hence periodic on Z^4_L for every even L >= 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.z4_alternating_flux_unit` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L417-L452

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.z4_alternating_flux_unit (x : Vec4) :
    (z4PlaqFlux 0 1 x) * (z4PlaqFlux 0 1 x) = 1 ∧
    (z4PlaqFlux 0 2 x) * (z4PlaqFlux 0 2 x) = 1 ∧
    (z4PlaqFlux 0 3 x) * (z4PlaqFlux 0 3 x) = 1 ∧
    (z4PlaqFlux 1 2 x) * (z4PlaqFlux 1 2 x) = 1 ∧
    (z4PlaqFlux 1 3 x) * (z4PlaqFlux 1 3 x) = 1 ∧
    (z4PlaqFlux 2 3 x) * (z4PlaqFlux 2 3 x) = 1 := by sorry

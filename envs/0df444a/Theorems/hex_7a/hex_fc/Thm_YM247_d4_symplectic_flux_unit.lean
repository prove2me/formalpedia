-- Prove2me | Theorems.hex_7a.hex_fc.Thm_YM247_d4_symplectic_flux_unit
-- name    : YM247.d4_symplectic_flux_unit
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:17:44.987064+00:00
-- url     : https://prove2.me/theorems/7afc09eb-4670-5758-b0ad-eda1e91cf959
-- title:
--   D4 symplectic flux unit: Theorem 1b: For the standard symplectic form B = e_0 ^ e_1 + e_2 ^ e_3, EVERY elementary
-- statement:
--   Theorem 1b: For the standard symplectic form B = e_0 ^ e_1 + e_2 ^ e_3, EVERY elementary
--       triangle (0, r1, r2) of D_4 has exact unit flux r1^T B r2 in {-1, +1} (square equals 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.d4_symplectic_flux_unit` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L91-L97

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.d4_symplectic_flux_unit :
    myAll (fun p =>
      let f := sympB p.1 p.2
      intEq (f * f) 1) d4OriginTriangles = true := by sorry

-- Prove2me | Theorems.hex_b9.hex_4c.Thm_Airr_8JABWM_SteinhausLittlewood_GInt_mul_conj_im
-- name    : Airr_8JABWM.SteinhausLittlewood.GInt.mul_conj_im
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:09:01.158543+00:00
-- url     : https://prove2.me/theorems/b94ca849-97de-5e7e-88f3-ef28fef66bc4
-- title:
--   Mul conj im (ARR-2026-2QJ14441Y18JABWM)
-- statement:
--   Formalized theorem `Airr_8JABWM.SteinhausLittlewood.GInt.mul_conj_im` from **Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geometry of U(n)** (`ARR-2026-2QJ14441Y18JABWM`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SteinhausLittlewood.lean` (`ARR-2026-2QJ14441Y18JABWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean#L74-L78

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem Airr_8JABWM.SteinhausLittlewood.GInt.mul_conj_im (a : GInt) : (a * a.conj).im = 0 := by sorry

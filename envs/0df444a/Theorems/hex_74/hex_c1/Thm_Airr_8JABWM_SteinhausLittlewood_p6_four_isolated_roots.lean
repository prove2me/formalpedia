-- Prove2me | Theorems.hex_74.hex_c1.Thm_Airr_8JABWM_SteinhausLittlewood_p6_four_isolated_roots
-- name    : Airr_8JABWM.SteinhausLittlewood.p6_four_isolated_roots
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:11:05.741366+00:00
-- url     : https://prove2.me/theorems/74c1df56-548a-59ad-ba19-fe03650744b5
-- title:
--   P6 four isolated roots: Five exact rational sign evaluations locate 4 distinct real roots of P_6(t):
-- statement:
--   Five exact rational sign evaluations locate 4 distinct real roots of P_6(t):
--       t0 in (-62/100, -61/100), t1 in (-39/100, -38/100),
--       t2 in (166/100, 167/100), t3 in (360/100, 361/100)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8JABWM.SteinhausLittlewood.p6_four_isolated_roots` from `src/lean/SteinhausLittlewood.lean` (`ARR-2026-2QJ14441Y18JABWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean#L411-L419

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem Airr_8JABWM.SteinhausLittlewood.p6_four_isolated_roots :
    P6rat (-62) 100 > 0 ∧ P6rat (-61) 100 < 0 ∧
    P6rat (-39) 100 < 0 ∧ P6rat (-38) 100 > 0 ∧
    P6rat 166 100 > 0   ∧ P6rat 167 100 < 0   ∧
    P6rat 360 100 < 0   ∧ P6rat 361 100 > 0 := by sorry

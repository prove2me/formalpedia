-- Prove2me | Theorems.hex_4c.hex_26.Thm_Airr_8JABWM_SteinhausLittlewood_cs_bessel_identity
-- name    : Airr_8JABWM.SteinhausLittlewood.cs_bessel_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:09:12.429253+00:00
-- url     : https://prove2.me/theorems/4c26c1e0-6083-5491-8faa-c74fced05a47
-- title:
--   Cs bessel identity: Exact 1-line Cauchy-Schwarz identity underlying Case 2:
-- statement:
--   Exact 1-line Cauchy-Schwarz identity underlying Case 2:
--       2*(1 - a*b) = (1 - a^2) + (1 - b^2) + (a - b)^2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8JABWM.SteinhausLittlewood.cs_bessel_identity` from `src/lean/SteinhausLittlewood.lean` (`ARR-2026-2QJ14441Y18JABWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean#L84-L94

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem Airr_8JABWM.SteinhausLittlewood.cs_bessel_identity (a b : Int) :
    2 * (1 - a * b) = (1 - a * a) + (1 - b * b) + (a - b) * (a - b) := by sorry

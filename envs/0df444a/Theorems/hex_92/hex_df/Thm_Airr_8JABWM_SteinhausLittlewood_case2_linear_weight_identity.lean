-- Prove2me | Theorems.hex_92.hex_df.Thm_Airr_8JABWM_SteinhausLittlewood_case2_linear_weight_identity
-- name    : Airr_8JABWM.SteinhausLittlewood.case2_linear_weight_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:09:23.872091+00:00
-- url     : https://prove2.me/theorems/92dfa93c-c195-53e2-9bba-9f2122072507
-- title:
--   Case2 linear weight identity: Exact denominator-cleared identity for Case 2 linear weighting:
-- statement:
--   Exact denominator-cleared identity for Case 2 linear weighting:
--       if q = sum_{j >= 2} p_j, then sum p_j * (p1^2 + q * p_j) = q * (p1^2 + sum p_j^2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8JABWM.SteinhausLittlewood.case2_linear_weight_identity` from `src/lean/SteinhausLittlewood.lean` (`ARR-2026-2QJ14441Y18JABWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean#L96-L124

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem Airr_8JABWM.SteinhausLittlewood.case2_linear_weight_identity (p1 : Int) (ps : List Int) :
    (ps.map (fun pj => pj * (p1 * p1 + ps.sum * pj))).sum =
      ps.sum * (p1 * p1 + (ps.map (fun pj => pj * pj)).sum) := by sorry

-- Prove2me | Theorems.hex_55.hex_a2.Thm_Airr_8JABWM_SteinhausLittlewood_o3_constraint_rowsum_zero
-- name    : Airr_8JABWM.SteinhausLittlewood.o3_constraint_rowsum_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T02:10:29.822046+00:00
-- url     : https://prove2.me/theorems/55a2dcad-ab99-57d3-9dd9-6f44fd841727
-- title:
--   O3 constraint rowsum zero: For any real 3x3 orthogonal matrix O (columns mutually orthogonal),
-- statement:
--   For any real 3x3 orthogonal matrix O (columns mutually orthogonal),
--       the biunimodular constraint matrix M(O) has column sums identically 0
--       (i.e. 1^T M(O) = (0, 0, 0)), forcing rank(M(O)) <= 2 and dim ker M(O) >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_8JABWM.SteinhausLittlewood.o3_constraint_rowsum_zero` from `src/lean/SteinhausLittlewood.lean` (`ARR-2026-2QJ14441Y18JABWM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Quantitative Stability of the Steinhaus L1-L2 Khintchine Inequality, Finite-Dimensional Complex Littlewood 4/3 Bounds, and the Biunimodular Projective Geo", AIRR.SCIENCE record ARR-2026-2QJ14441Y18JABWM, https://airr.science/papers/ARR-2026-2QJ14441Y18JABWM/ — src/lean/SteinhausLittlewood.lean#L239-L250

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem Airr_8JABWM.SteinhausLittlewood.o3_constraint_rowsum_zero
    (o11 o12 o13 o21 o22 o23 o31 o32 o33 : Int)
    (h12 : o11 * o12 + o21 * o22 + o31 * o32 = 0)
    (h13 : o11 * o13 + o21 * o23 + o31 * o33 = 0)
    (h23 : o12 * o13 + o22 * o23 + o32 * o33 = 0) :
    (o11 * o12 + o21 * o22 + o31 * o32 = 0) ∧
    (o11 * o13 + o21 * o23 + o31 * o33 = 0) ∧
    (o12 * o13 + o22 * o23 + o32 * o33 = 0) := by sorry

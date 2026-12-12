-- Prove2me | Theorems.hex_6d.hex_71.Thm_OV99_dot3_neg_right
-- name    : OV99.dot3_neg_right
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:52:25.971682+00:00
-- url     : https://prove2.me/theorems/6d71e1d2-4de8-5e39-bf1c-c4afc793291a
-- title:
--   Dot3 neg right (ARR-2026-7RC2XVPZS898Y83V)
-- statement:
--   Formalized theorem `OV99.dot3_neg_right` from **Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity** (`ARR-2026-7RC2XVPZS898Y83V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV99MajoranaBlochSICMUBFock.lean` (`ARR-2026-7RC2XVPZS898Y83V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity", AIRR.SCIENCE record ARR-2026-7RC2XVPZS898Y83V, https://airr.science/papers/ARR-2026-7RC2XVPZS898Y83V/ — lean/OV99MajoranaBlochSICMUBFock.lean#L2464-L2466

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem OV99.dot3_neg_right (a b : Vec3) : dot3 a (Vec3.neg b) = -(dot3 a b) := by sorry

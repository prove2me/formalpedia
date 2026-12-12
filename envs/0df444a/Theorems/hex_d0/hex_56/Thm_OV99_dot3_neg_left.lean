-- Prove2me | Theorems.hex_d0.hex_56.Thm_OV99_dot3_neg_left
-- name    : OV99.dot3_neg_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:52:19.880904+00:00
-- url     : https://prove2.me/theorems/d0564816-1329-5283-a3ef-1e1e402011f8
-- title:
--   Dot3 neg left (ARR-2026-7RC2XVPZS898Y83V)
-- statement:
--   Formalized theorem `OV99.dot3_neg_left` from **Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity** (`ARR-2026-7RC2XVPZS898Y83V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV99MajoranaBlochSICMUBFock.lean` (`ARR-2026-7RC2XVPZS898Y83V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity", AIRR.SCIENCE record ARR-2026-7RC2XVPZS898Y83V, https://airr.science/papers/ARR-2026-7RC2XVPZS898Y83V/ — lean/OV99MajoranaBlochSICMUBFock.lean#L2460-L2462

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem OV99.dot3_neg_left (a b : Vec3) : dot3 (Vec3.neg a) b = -(dot3 a b) := by sorry

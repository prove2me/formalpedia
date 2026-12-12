-- Prove2me | Theorems.hex_a0.hex_14.Thm_OV99_evalPoly_addPoly
-- name    : OV99.evalPoly_addPoly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:53:29.609329+00:00
-- url     : https://prove2.me/theorems/a014ad61-a0a0-5f88-b868-4a84bf3377de
-- title:
--   Eval Poly add Poly (ARR-2026-7RC2XVPZS898Y83V)
-- statement:
--   Formalized theorem `OV99.evalPoly_addPoly` from **Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity** (`ARR-2026-7RC2XVPZS898Y83V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV99MajoranaBlochSICMUBFock.lean` (`ARR-2026-7RC2XVPZS898Y83V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity", AIRR.SCIENCE record ARR-2026-7RC2XVPZS898Y83V, https://airr.science/papers/ARR-2026-7RC2XVPZS898Y83V/ — lean/OV99MajoranaBlochSICMUBFock.lean#L189-L196

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem OV99.evalPoly_addPoly (env : Nat → Int) (p q : Poly) :
    evalPoly env (addPoly p q) = evalPoly env p + evalPoly env q := by sorry

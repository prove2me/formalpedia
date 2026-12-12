-- Prove2me | Theorems.hex_a4.hex_f6.Thm_OV99_evalPoly_mulPoly
-- name    : OV99.evalPoly_mulPoly
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:53:47.270141+00:00
-- url     : https://prove2.me/theorems/a4f6f8ed-3e76-54dc-8aa0-d738b092da78
-- title:
--   Eval Poly mul Poly (ARR-2026-7RC2XVPZS898Y83V)
-- statement:
--   Formalized theorem `OV99.evalPoly_mulPoly` from **Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity** (`ARR-2026-7RC2XVPZS898Y83V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV99MajoranaBlochSICMUBFock.lean` (`ARR-2026-7RC2XVPZS898Y83V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity", AIRR.SCIENCE record ARR-2026-7RC2XVPZS898Y83V, https://airr.science/papers/ARR-2026-7RC2XVPZS898Y83V/ — lean/OV99MajoranaBlochSICMUBFock.lean#L212-L218

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem OV99.evalPoly_mulPoly (env : Nat → Int) (p q : Poly) :
    evalPoly env (mulPoly p q) = evalPoly env p * evalPoly env q := by sorry

-- Prove2me | Theorems.hex_a2.hex_ad.Thm_OV99_evalMono_insertVar
-- name    : OV99.evalMono_insertVar
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:51:53.462847+00:00
-- url     : https://prove2.me/theorems/a2ad16d0-f1eb-5d18-b83f-b5142a3571de
-- title:
--   Eval Mono insert Var (ARR-2026-7RC2XVPZS898Y83V)
-- statement:
--   Formalized theorem `OV99.evalMono_insertVar` from **Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity** (`ARR-2026-7RC2XVPZS898Y83V`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV99MajoranaBlochSICMUBFock.lean` (`ARR-2026-7RC2XVPZS898Y83V`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Majorana-Bloch Coherent-State Representation of Rank-2 Permanents, Tight-Frame Upper Bounds, Exact Qubit SIC-POVM, Balanced n=5 Bipyramid, and 3-MUB Rigidity", AIRR.SCIENCE record ARR-2026-7RC2XVPZS898Y83V, https://airr.science/papers/ARR-2026-7RC2XVPZS898Y83V/ — lean/OV99MajoranaBlochSICMUBFock.lean#L140-L149

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem OV99.evalMono_insertVar (env : Nat → Int) (k : Nat) (m : Mono) :
    evalMono env (insertVar k m) = env k * evalMono env m := by sorry

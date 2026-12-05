-- Prove2me | Theorems.hex_6f.hex_ff.Thm_WeilConjectures_PoincareDuality_TraceFK_curve_openFiniteConstTrace_baseChange
-- name    : WeilConjectures.PoincareDuality.TraceFK.curve_openFiniteConstTrace_baseChange
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T12:12:08.26015+00:00
-- url     : https://prove2.me/theorems/6fff1986-797d-5e7e-86a2-d0cec070ba5f
-- title:
--   The finite trace with supports commutes with base change
-- statement:
--   In a cartesian situation, the trace $p_*j_!B\to B$ on constant sheaves commutes with base change.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_6d.hex_78.Def_WeilConjectures_Etale_TraceFlatPieceHeavy2
import Definitions.hex_a4.hex_9e.Def_WeilConjectures_PoincareDuality_TraceFKQfTraceConstZeroReadbackHeavy
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
variable {U P Y U' P' Y' : Scheme.{0}}
  (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] [IsFinite p] [IsFinite p']
  {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)
  [Flat (j ≫ p)] [LocallyOfFinitePresentation (j ≫ p)]
  [Flat (j' ≫ p')] [LocallyOfFinitePresentation (j' ≫ p')]
  (B : Ab.{1})

theorem WeilConjectures.PoincareDuality.TraceFK.curve_openFiniteConstTrace_baseChange :
    let C := (shriek j).obj (const U B)
    let C' := (shriek j').obj (const U' B)
    let e : (smallEtalePullback i).obj C ⟶ C' :=
      (shriekCartesianIso j i u j' hJ).hom.app (const U B) ≫
        (shriek j').map (constIso u B).hom
    (smallEtalePullback v).map (openFiniteConstTrace j p B) ≫ (constIso v B).hom =
      (bcMap hP).app C ≫ (smallEtalePushforward p').map e ≫
        openFiniteConstTrace j' p' B := by sorry

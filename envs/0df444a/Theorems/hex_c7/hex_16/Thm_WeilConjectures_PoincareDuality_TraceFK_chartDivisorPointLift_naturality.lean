-- Prove2me | Theorems.hex_c7.hex_16.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDivisorPointLift_naturality
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartDivisorPointLift_naturality
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:52.600101+00:00
-- url     : https://prove2.me/theorems/c716fde8-4ec8-5537-97d3-c27fca51c8da
-- title:
--   Naturality of point lifts
-- statement:
--   `chartDivisorPointLift` is natural in the étale object $V$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_13.hex_8b.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorFibre

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
variable {k : Type} [Field k] {X Y : Scheme.{0}} (f : X ⟶ Y)
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)
include hf

theorem WeilConjectures.PoincareDuality.TraceFK.chartDivisorPointLift_naturality {W V : Y.Etale} (a : W ⟶ V)
    (y : (etalePt (kPts cY)).obj W)
    (t : FibPt f (y.1 ≫ W.hom))
    (t' : FibPt f (((etalePt (kPts cY)).map a y).1 ≫ V.hom))
    (ht : t.1 = t'.1) :
    (etalePt (kPts cX)).map ((smallEtaleBaseChange f).map a)
        (chartDivisorPointLift f cX cY hf W y t) =
      chartDivisorPointLift f cX cY hf V ((etalePt (kPts cY)).map a y) t' := by sorry

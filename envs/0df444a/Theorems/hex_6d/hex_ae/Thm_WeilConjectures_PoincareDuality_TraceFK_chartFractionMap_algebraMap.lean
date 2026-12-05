-- Prove2me | Theorems.hex_6d.hex_ae.Thm_WeilConjectures_PoincareDuality_TraceFK_chartFractionMap_algebraMap
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartFractionMap_algebraMap
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:21:51.190318+00:00
-- url     : https://prove2.me/theorems/6daea269-82fb-5c5e-a853-b50526a80398
-- title:
--   The map of fraction fields extends the map of rings
-- statement:
--   On elements of the ring of the chart, `chartFractionMap` is the ring map.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5f.hex_64.Def_WeilConjectures_PoincareDuality_TraceFKChartFractionSquare

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (dX : ChartData X) (dY : ChartData Y)
attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg
variable
  (a : Spec dX.B ⟶ Spec dY.B)
  (b : ((smallEtaleBaseChange (genericMap X)).obj dX.obj).left ⟶
    ((smallEtaleBaseChange (genericMap Y)).obj dY.obj).left)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.chartFractionMap_algebraMap
    (h : b ≫ pullback.fst dY.obj.hom (genericMap Y) =
      pullback.fst dX.obj.hom (genericMap X) ≫ a) (x : dY.B) :
    chartFractionMap dX dY b (algebraMap dY.B dY.L x) =
      algebraMap dX.B dX.L ((Spec.preimage a) x) := by sorry

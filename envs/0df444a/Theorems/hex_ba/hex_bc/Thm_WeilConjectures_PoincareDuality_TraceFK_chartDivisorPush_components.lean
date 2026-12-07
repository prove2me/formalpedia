-- Prove2me | Theorems.hex_ba.hex_bc.Thm_WeilConjectures_PoincareDuality_TraceFK_chartDivisorPush_components
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartDivisorPush_components
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:30:19.256151+00:00
-- url     : https://prove2.me/theorems/babca883-01aa-570d-96e2-1a77a016f6db
-- title:
--   Pushforward of divisors through the components
-- statement:
--   Here $f:X\to Y$ is a finite morphism of smooth curves over $k$ with structure maps $c_X$, $c_Y$; `Dq c` is the sheaf of divisors on the $k$-points, and `d` an affine integral chart of $Y$. The pushforward of the divisor of $s$ at $y$ is the sum, over the components of the preimage and the points above $y$ in them, of the orders of $s$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_52.hex_7e.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy2
import Mathlib
import Definitions.hex_b7.hex_31.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushComponents

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open scoped BigOperators
open private WeilConjectures.PoincareDuality.TraceFK.chartIndex from Definitions.hex_b7.hex_31.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushComponents
open private chartIndex from Definitions.hex_b7.hex_31.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushComponents
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 cY] (hf : f ≫ cY = cX)
  (d : ChartData Y)
  (y : (etalePt (kPts cY)).obj d.obj)
local notation "I" => chartIndex f d
set_option backward.isDefEq.respectTransparency.types false
include hf

theorem WeilConjectures.PoincareDuality.TraceFK.chartDivisorPush_components
    (s : ToType ((Gpush X).obj.obj (op (chartDivisorCover f d)))) :
    let : Fintype I := Fintype.ofFinite _
    Cech.val ((chartDivisorPush f cX cY hf).hom.app (op d.obj)
      ((divMap cX).hom.app (op (chartDivisorCover f d)) s)) y =
      ∑ i : I, ∑ᶠ t : FibPt (chartDivisorCoverMap f cX d i) y.1,
        Cech.val ((divMap cX).hom.app (op (chartDivisorCoverData f cX d i).obj)
          ((Gpush X).obj.map (chartDivisorCoverInclusion f cX d i).op s))
          (chartDivisorCoverRationalFibreEquiv f cX cY hf d y i t).1 := by sorry

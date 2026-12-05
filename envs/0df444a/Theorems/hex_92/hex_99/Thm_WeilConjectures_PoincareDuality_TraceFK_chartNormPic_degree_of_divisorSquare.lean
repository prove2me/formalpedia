-- Prove2me | Theorems.hex_92.hex_99.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNormPic_degree_of_divisorSquare
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartNormPic_degree_of_divisorSquare
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:32:45.187377+00:00
-- url     : https://prove2.me/theorems/9299646d-fabe-548f-85fc-e85c4fb9f9ac
-- title:
--   The norm preserves degrees on Picard groups
-- statement:
--   Here $f:X\to Y$ is a finite morphism of smooth curves over $k$ with structure maps $c_X$, $c_Y$, and `Dq c` the sheaf of divisors on the $k$-points. Given a map of divisor sequences whose outer components are the norm and the pushforward of divisors, the induced map on Picard groups preserves degree.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_52.hex_7e.Def_WeilConjectures_PoincareDuality_TraceFKChartDivisorPushHeavy2
import Mathlib
import Definitions.hex_51.hex_ae.Def_WeilConjectures_CurveSetup
import Definitions.hex_3e.hex_62.Def_WeilConjectures_Curve_PicPic0
import Definitions.hex_51.hex_b7.Def_WeilConjectures_Etale_GmPushforwardComparisonRootsOfUnity
import Definitions.hex_ae.hex_b5.Def_WeilConjectures_PoincareDuality_TraceFKChartNormGm

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f]
  (cX : X ⟶ Spec (.of k)) (cY : Y ⟶ Spec (.of k)) (hf : f ≫ cY = cX)
  [IsIntegral X] [IsIntegral Y] [SmoothOfRelativeDimension 1 cX] [SmoothOfRelativeDimension 1 cY]
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option backward.isDefEq.respectTransparency.types false
include hf

theorem WeilConjectures.PoincareDuality.TraceFK.chartNormPic_degree_of_divisorSquare [IsProper cX] [IsProper cY] [Flat f]
    [IsLocallyNoetherian Y] (a : (divSeq cX).map (smallEtalePushforward f) ⟶ divSeq cY)
    (h₁ : a.τ₁ = chartNormGm f) (h₃ : a.τ₃ = chartDivisorPush f cX cY hf)
    (z : @AlgebraicCurve.Pic k X.functionField _ _ (ffAlg cX)) :
    let : Algebra k X.functionField := ffAlg cX
    let : Algebra k Y.functionField := ffAlg cY
    let : AlgebraicCurve.IsCurveOver k X.functionField := WeilConjectures.isCurveOver_functionField cX
    let : AlgebraicCurve.IsCurveOver k Y.functionField := WeilConjectures.isCurveOver_functionField cY
    WeilConjectures.Curve.picDeg k Y.functionField ((picEquivH1Gm cY).symm
      (Sheaf.H.map (chartNormGm f) 1
        ((HFiniteEquiv f (Gm X) 1).symm (picEquivH1Gm cX z)))) =
      WeilConjectures.Curve.picDeg k X.functionField z := by sorry

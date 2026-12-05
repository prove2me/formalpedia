-- Prove2me | Theorems.hex_c6.hex_13.Thm_WeilConjectures_PoincareDuality_TraceFK_chartCurveTrace_transfer
-- name    : WeilConjectures.PoincareDuality.TraceFK.chartCurveTrace_transfer
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:12:30.757748+00:00
-- url     : https://prove2.me/theorems/c6135c2c-1f26-5eea-a3ca-d763c54c64ee
-- title:
--   The trace of curves is compatible with transfer
-- statement:
--   For a finite flat map of smooth proper curves $f:X\to Y$ over $k$ and $n$ invertible, the transfer $H^2(X,\mathbb Z/n)\to H^2(Y,\mathbb Z/n)$ is compatible with the identifications $H^2\cong\mathbb Z/n$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_23.hex_af.Def_WeilConjectures_Etale_EtalePointDataHeavy
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_e4.hex_d4.Def_WeilConjectures_Etale_TraceFlatClopenRankHeavy
import Definitions.hex_6c.hex_fe.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy1
import Definitions.hex_01.hex_32.Def_WeilConjectures_Etale_TraceFlatDegreeZeroHeavy2
import Definitions.hex_9d.hex_e8.Def_WeilConjectures_Etale_TraceFlatLocalSectionsHeavy
import Definitions.hex_48.hex_e8.Def_WeilConjectures_Etale_TraceFlatSiteRankHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_d7.hex_5a.Def_WeilConjectures_HigherDirectImage_CurveFibrePicHeavy2
import Mathlib

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.TraceFlat
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]
  (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] [IsDominant f]
  [IsLocallyNoetherian Y]
  (cX : X ⟶ Spec (.of k)) [IsProper cX] [SmoothOfRelativeDimension 1 cX]
  (cY : Y ⟶ Spec (.of k)) [IsProper cY] [SmoothOfRelativeDimension 1 cY] (hf : f ≫ cY = cX)
set_option backward.isDefEq.respectTransparency.types false
include hf

theorem WeilConjectures.PoincareDuality.TraceFK.chartCurveTrace_transfer (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)
    {ζ : k} (hζ : IsPrimitiveRoot ζ n) (z : (constZN X n).H 2) :
    HigherDirectImage.Curve.H2muEquivZMod cY n hn
      (Sheaf.H.map (phi cY n hζ) 2 (transferH f (finiteFlatTrace f) (ZN n) 2 z)) =
      HigherDirectImage.Curve.H2muEquivZMod cX n hn (Sheaf.H.map (phi cX n hζ) 2 z) := by sorry

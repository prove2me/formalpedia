-- Prove2me | Theorems.hex_8c.hex_be.Thm_WeilConjectures_PoincareDuality_OpenDivisors_picOpen_placeClass
-- name    : WeilConjectures.PoincareDuality.OpenDivisors.picOpen_placeClass
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T03:26:40.497635+00:00
-- url     : https://prove2.me/theorems/8cbe4101-ad88-5a42-a086-43b8c0692c69
-- title:
--   A point outside the open has zero class
-- statement:
--   If $x$ is a $K$-point of $X$ outside $U$, the image under `picOpen` of the class of $x$ is zero.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_b5.hex_ad.Def_WeilConjectures_Etale_GaloisCechHeavy
import Definitions.hex_99.hex_1c.Def_WeilConjectures_GaloisCohomology_AmitsurComplexHeavy
import Definitions.hex_15.hex_85.Def_WeilConjectures_GaloisCohomology_InflationHeavy
import Definitions.hex_9b.hex_0d.Def_WeilConjectures_PoincareDuality_CurveDualityOpenPicardHeavy2
import Mathlib

open WeilConjectures WeilConjectures.PoincareDuality
open WeilConjectures.PoincareDuality.OpenDivisors
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicCurve Opposite FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K] {U : Scheme.{0}}
  [IsIntegral U] [CompactSpace U] (d : U ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 d]
  [Algebra (RatFunc K) U.functionField] [FiniteDimensional (RatFunc K) U.functionField]
variable {X : Scheme.{0}} [IsIntegral X] [CompactSpace X] (c : X ⟶ Spec (.of K))
  [SmoothOfRelativeDimension 1 c] [IsProper c] (j : U ⟶ X) [IsOpenImmersion j]

theorem WeilConjectures.PoincareDuality.OpenDivisors.picOpen_placeClass [SmoothOfRelativeDimension 1 (j ≫ c)]
    (x : Points c) (hx : ∀ u, point c j u ≠ x) :
    letI := ffAlg c
    picOpen c j (Curve.placeClass (placeOf c x)) = 0 := by sorry

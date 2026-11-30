-- Prove2me | Theorems.hex_a8.hex_50.Thm_SoberonConvexBody_angular_setIntegral
-- name    : SoberonConvexBody.angular_setIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:47:03.997702+00:00
-- url     : https://prove2.me/theorems/a850004c-b863-5b1f-90ca-383545bd9b06
-- title:
--   Soberon Convex Body: angular set Integral
-- statement:
--   The Soberon Convex Body construction uses the angular set Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/PolarGeneral.lean#L15-L84
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/PolarGeneral.lean#L15-L84

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.angular_setIntegral
    (K : Set E4) (hK : MeasurableSet K)
    (w : SphereGeometry.UnitSphere -> Real) (hw : Measurable w)
    (hw0 : forall u, 0 ≤ w u)
    (hmem : forall u : SphereGeometry.UnitSphere, forall r : Set.Ioi (0 : Real),
      (r : Real) • (u : E4) ∈ K ↔ (r : Real)^4 ≤ w u)
    (g : E4 -> Real) (hg : Measurable g)
    (hangular : forall r : Real, 0 < r -> forall u : E4, norm u = 1 ->
      g (r • u) = g u) :
    (∫ x in K, g x) = (1/4 : Real) *
      ∫ u : SphereGeometry.UnitSphere, g (u : E4) * w u
        ∂SphereGeometry.sphereVolume := by sorry

-- Prove2me | Theorems.hex_92.hex_aa.Thm_SoberonConvexBody_Ellipsoid_inner_error_polynomial
-- name    : SoberonConvexBody.Ellipsoid.inner_error_polynomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:51.766135+00:00
-- url     : https://prove2.me/theorems/92aacc00-683c-5cd4-b189-bb1424607531
-- title:
--   Ellipsoid: inner error polynomial
-- statement:
--   The Ellipsoid construction uses the inner error polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L140-L149
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L140-L149

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.inner_error_polynomial (e : E4 ≃ₗ[Real] E4) (x : E4) :
    inner Real x (e x-x) =
      ∑ i : Fin 4, ∑ j : Fin 4, errorMatrix e i j * (x i*x j) := by sorry

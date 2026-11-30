-- Prove2me | Theorems.hex_89.hex_89.Thm_SoberonConvexBody_Ellipsoid_firstPolynomial_eq
-- name    : SoberonConvexBody.Ellipsoid.firstPolynomial_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:50:55.478644+00:00
-- url     : https://prove2.me/theorems/8989e5d7-8098-594f-a0bf-94f519282a6f
-- title:
--   Ellipsoid: first Polynomial eq
-- statement:
--   The Ellipsoid construction uses the first Polynomial eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L154-L159
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L154-L159

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.firstPolynomial_eq (e : E4 ≃ₗ[Real] E4) (t : E4) (u : UnitSphere) :
    firstPolynomial e t u =
      1+4*inner Real (u : E4) (e (u : E4)-(u : E4))-4*inner Real (u : E4) t := by sorry

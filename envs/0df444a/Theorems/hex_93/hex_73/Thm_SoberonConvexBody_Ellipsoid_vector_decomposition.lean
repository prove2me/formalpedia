-- Prove2me | Theorems.hex_93.hex_73.Thm_SoberonConvexBody_Ellipsoid_vector_decomposition
-- name    : SoberonConvexBody.Ellipsoid.vector_decomposition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:49:03.708127+00:00
-- url     : https://prove2.me/theorems/9373483d-1da0-5f70-a4c1-ef6ea80d024b
-- title:
--   Ellipsoid: vector decomposition
-- statement:
--   The Ellipsoid construction uses the vector decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L121-L124
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/AffineBall.lean#L121-L124

import Definitions.hex_48.hex_bd.Def_SoberonConvexBody_EllipsoidExpansion
import Definitions.hex_0a.hex_1b.Def_SoberonConvexBody_PolarGeneral
import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Ellipsoid
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity

theorem SoberonConvexBody.Ellipsoid.vector_decomposition (x : E4) :
    x = ∑ j : Fin 4, x j • coordinateVector j := by sorry

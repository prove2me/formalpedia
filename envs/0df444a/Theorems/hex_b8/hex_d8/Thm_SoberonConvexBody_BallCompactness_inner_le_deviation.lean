-- Prove2me | Theorems.hex_b8.hex_d8.Thm_SoberonConvexBody_BallCompactness_inner_le_deviation
-- name    : SoberonConvexBody.BallCompactness.inner_le_deviation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:59:23.172466+00:00
-- url     : https://prove2.me/theorems/b8d83544-39d1-56dc-8d59-00fdac2bdf1d
-- title:
--   Ball Compactness: inner le deviation
-- statement:
--   The Ball Compactness construction uses the inner le deviation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L116-L133
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/BallCompactness.lean#L116-L133

import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Definitions.hex_88.hex_cd.Def_SoberonConvexBody_BallCompactness
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallCompactness
open Set MeasureTheory Filter
open scoped BigOperators Topology
open Tensors SphereGeometry BallLocal BallReflection

theorem SoberonConvexBody.BallCompactness.inner_le_deviation (p : Param) (i j : Fin 4) (hij : i ≠ j) :
    |inner Real (p.1 i) (p.1 j)| ≤ deviation p := by sorry

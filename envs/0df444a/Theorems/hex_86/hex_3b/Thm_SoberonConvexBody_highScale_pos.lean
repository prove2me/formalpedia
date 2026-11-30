-- Prove2me | Theorems.hex_86.hex_3b.Thm_SoberonConvexBody_highScale_pos
-- name    : SoberonConvexBody.highScale_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:43:07.281131+00:00
-- url     : https://prove2.me/theorems/863b2811-0018-5285-8539-f80a4181ccd1
-- title:
--   Soberon Convex Body: high Scale pos
-- statement:
--   The Soberon Convex Body construction uses the high Scale pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L331-L342
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/GeometryCore.lean#L331-L342

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_58.hex_ae.Def_SoberonConvexBody_Cells
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
import Definitions.hex_2e.hex_23.Def_SoberonConvexBody_FrameGeometry
import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators

theorem SoberonConvexBody.highScale_pos (i : Fin 5) : 0 < highScale i := by sorry

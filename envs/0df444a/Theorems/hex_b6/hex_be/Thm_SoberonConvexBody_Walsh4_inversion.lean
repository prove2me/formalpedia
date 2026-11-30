-- Prove2me | Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_Walsh4_inversion
-- name    : SoberonConvexBody.Walsh4.inversion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:48.027202+00:00
-- url     : https://prove2.me/theorems/b6beeb5f-0a10-4213-b52a-ef786e7ea39e
-- title:
--   Walsh4: inversion
-- statement:
--   Walsh inversion on the 4-dimensional Boolean cube.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L78-L103
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L78-L103

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Walsh4.inversion (m : Pattern → ℝ) (s : Pattern) :
    m s = (1 / 16 : ℝ) * ∑ I : Index, char I s * transform m I := by sorry

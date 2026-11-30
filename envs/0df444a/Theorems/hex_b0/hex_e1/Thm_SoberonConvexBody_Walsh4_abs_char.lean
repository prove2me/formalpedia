-- Prove2me | Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
-- name    : SoberonConvexBody.Walsh4.abs_char
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:23.920015+00:00
-- url     : https://prove2.me/theorems/b0e1b79f-d705-4ced-b83b-cbb5493ab6ae
-- title:
--   Walsh4: abs char
-- statement:
--   Every Boolean Walsh character has absolute value one.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L46-L47
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L46-L47

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Walsh4.abs_char (I : Index) (s : Pattern) : |char I s| = 1 := by sorry

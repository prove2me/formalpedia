-- Prove2me | Theorems.hex_c1.hex_20.Thm_SoberonConvexBody_Walsh4_char_orthogonality
-- name    : SoberonConvexBody.Walsh4.char_orthogonality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:32.606124+00:00
-- url     : https://prove2.me/theorems/c120c352-6857-5f86-9da3-47587a476d70
-- title:
--   Walsh4: char orthogonality
-- statement:
--   Real form of character orthogonality.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L69-L75
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L69-L75

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Walsh4.char_orthogonality (s t : Pattern) :
    (∑ I : Index, char I s * char I t) = if s = t then 16 else 0 := by sorry

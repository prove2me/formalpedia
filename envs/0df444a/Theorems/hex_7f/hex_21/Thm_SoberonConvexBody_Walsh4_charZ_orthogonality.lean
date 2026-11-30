-- Prove2me | Theorems.hex_7f.hex_21.Thm_SoberonConvexBody_Walsh4_charZ_orthogonality
-- name    : SoberonConvexBody.Walsh4.charZ_orthogonality
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:31.673792+00:00
-- url     : https://prove2.me/theorems/7f21f17b-a6bd-5a0f-b86f-4096ebe51365
-- title:
--   Walsh4: char Z orthogonality
-- statement:
--   Orthogonality of the 16 Walsh characters.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L55-L58
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Walsh4.lean#L55-L58

import Mathlib
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Walsh4
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem SoberonConvexBody.Walsh4.charZ_orthogonality :
    ∀ s t : Pattern,
      (∑ I : Index, charZ I s * charZ I t) = if s = t then 16 else 0 := by sorry

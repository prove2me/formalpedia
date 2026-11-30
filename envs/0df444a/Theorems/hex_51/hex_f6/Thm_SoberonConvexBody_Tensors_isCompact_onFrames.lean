-- Prove2me | Theorems.hex_51.hex_f6.Thm_SoberonConvexBody_Tensors_isCompact_onFrames
-- name    : SoberonConvexBody.Tensors.isCompact_onFrames
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:36:18.187505+00:00
-- url     : https://prove2.me/theorems/51f60b04-8d90-555a-9bc2-46dc85214db6
-- title:
--   Tensors: is Compact on Frames
-- statement:
--   The compact frame locus, in the original unbundled representation.
--
--   Source: https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L46-L62
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/Tensors.lean#L46-L62

import Definitions.hex_f0.hex_37.Def_SoberonConvexBody_TensorZeroClassification
import Definitions.hex_dc.hex_1f.Def_SoberonConvexBody_Tensors
set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open Set

theorem SoberonConvexBody.Tensors.isCompact_onFrames : IsCompact {q : Fin 4 -> E4 | IsONFrame q} := by sorry

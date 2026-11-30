-- Prove2me | Theorems.hex_58.hex_23.Thm_P2M_Gleason_cross_self__069b69a94b14
-- name    : P2M_Gleason_cross_self__069b69a94b14
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:12:58.153182+00:00
-- url     : https://prove2.me/theorems/58235611-95f8-4447-960f-aadeda349b9e
-- title:
--   P2 M Gleason cross self  069b69a94b14: P2 M Gleason cross self  069b69a94b14
-- statement:
--   The P2 M Gleason cross self  069b69a94b14 construction uses the P2 M Gleason cross self  069b69a94b14 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L69-L70
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Extremal.lean#L69-L70

module
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Definitions.hex_52.hex_14.Def_GleasonFinite_Gleason_Extremal
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real Filter Topology
open scoped Matrix InnerProductSpace
open Gleason

theorem P2M_Gleason_cross_self__069b69a94b14 (v : EuclideanSpace ℝ (Fin 3)) : cross v v = 0 := by sorry

alias «Gleason».«cross_self'» := P2M_Gleason_cross_self__069b69a94b14

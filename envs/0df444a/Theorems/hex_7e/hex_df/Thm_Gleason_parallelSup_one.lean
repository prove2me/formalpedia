-- Prove2me | Theorems.hex_7e.hex_df.Thm_Gleason_parallelSup_one
-- name    : Gleason.parallelSup_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:10:33.023438+00:00
-- url     : https://prove2.me/theorems/7edf36a6-f1e4-45d2-857b-f3e684b93fad
-- title:
--   Gleason: parallel Sup one
-- statement:
--   The Gleason construction uses the parallel Sup one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L387-L388
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L387-L388

module
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
public import Definitions.hex_30.hex_9c.Def_GleasonFinite_Gleason_Warmup
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Order.Basic
public import Definitions.hex_29.hex_85.Def_GleasonFinite_Gleason_SimpleFrame
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace
open Gleason
variable {p : EuclideanSpace ℝ (Fin 3)} {f : EuclideanSpace ℝ (Fin 3) → ℝ} {l : ℝ}

theorem Gleason.parallelSup_one (hp : ‖p‖ = 1) : parallelSup p f 1 = f p := by sorry

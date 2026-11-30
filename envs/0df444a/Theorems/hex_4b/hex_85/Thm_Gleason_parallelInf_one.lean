-- Prove2me | Theorems.hex_4b.hex_85.Thm_Gleason_parallelInf_one
-- name    : Gleason.parallelInf_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:11:38.856289+00:00
-- url     : https://prove2.me/theorems/4b851aeb-c07c-4526-9b22-309b7f10d595
-- title:
--   Gleason: parallel Inf one
-- statement:
--   The Gleason construction uses the parallel Inf one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L390-L391
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L390-L391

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

theorem Gleason.parallelInf_one (hp : ‖p‖ = 1) : parallelInf p f 1 = f p := by sorry

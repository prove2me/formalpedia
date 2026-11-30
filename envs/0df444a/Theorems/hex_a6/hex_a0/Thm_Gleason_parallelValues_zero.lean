-- Prove2me | Theorems.hex_a6.hex_a0.Thm_Gleason_parallelValues_zero
-- name    : Gleason.parallelValues_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:08:20.018524+00:00
-- url     : https://prove2.me/theorems/a6a0f314-2d90-4729-bff9-f1c35a49ad94
-- title:
--   Gleason: parallel Values zero
-- statement:
--   The Gleason construction uses the parallel Values zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L362-L370
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L362-L370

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

theorem Gleason.parallelValues_zero (hE : ∀ e ∈ equator p, f e = 0) :
    parallelValues p f 0 = {0} := by sorry

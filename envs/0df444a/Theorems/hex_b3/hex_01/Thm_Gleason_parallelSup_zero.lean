-- Prove2me | Theorems.hex_b3.hex_01.Thm_Gleason_parallelSup_zero
-- name    : Gleason.parallelSup_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:46:55.729801+00:00
-- url     : https://prove2.me/theorems/b3011111-2d08-4fab-a9a7-41cd1c1fb69d
-- title:
--   Gleason: parallel Sup zero
-- statement:
--   The Gleason construction uses the parallel Sup zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L381-L382
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L381-L382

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

theorem Gleason.parallelSup_zero (hE : ∀ e ∈ equator p, f e = 0) : parallelSup p f 0 = 0 := by sorry

-- Prove2me | Theorems.hex_a1.hex_63.Thm_Gleason_bddBelow_parallelValues
-- name    : Gleason.bddBelow_parallelValues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:08:11.152243+00:00
-- url     : https://prove2.me/theorems/a163f348-accd-4291-8fd1-7060d802be07
-- title:
--   Gleason: bdd Below parallel Values
-- statement:
--   The Gleason construction uses the bdd Below parallel Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L313-L317
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L313-L317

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

theorem Gleason.bddBelow_parallelValues (h0 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → 0 ≤ f u) :
    BddBelow (parallelValues p f l) := by sorry

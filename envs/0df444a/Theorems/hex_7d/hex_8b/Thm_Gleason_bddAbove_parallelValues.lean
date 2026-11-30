-- Prove2me | Theorems.hex_7d.hex_8b.Thm_Gleason_bddAbove_parallelValues
-- name    : Gleason.bddAbove_parallelValues
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:07:55.408819+00:00
-- url     : https://prove2.me/theorems/7d8bf7ba-469c-57c1-bff7-2ed48e9f74b8
-- title:
--   Gleason: bdd Above parallel Values
-- statement:
--   The Gleason construction uses the bdd Above parallel Values property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L307-L311
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L307-L311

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

theorem Gleason.bddAbove_parallelValues (h1 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ 1) :
    BddAbove (parallelValues p f l) := by sorry

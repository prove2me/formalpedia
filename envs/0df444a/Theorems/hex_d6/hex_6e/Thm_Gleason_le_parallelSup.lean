-- Prove2me | Theorems.hex_d6.hex_6e.Thm_Gleason_le_parallelSup
-- name    : Gleason.le_parallelSup
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:41:11.101962+00:00
-- url     : https://prove2.me/theorems/d66eadb6-5889-4a05-8d46-803257d197e8
-- title:
--   Gleason: le parallel Sup
-- statement:
--   The Gleason construction uses the le parallel Sup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L319-L322
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L319-L322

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

theorem Gleason.le_parallelSup (h1 : ∀ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 → f u ≤ 1)
    {s : EuclideanSpace ℝ (Fin 3)} (hs : s ∈ northern p) :
    f s ≤ parallelSup p f (latitude p s) := by sorry

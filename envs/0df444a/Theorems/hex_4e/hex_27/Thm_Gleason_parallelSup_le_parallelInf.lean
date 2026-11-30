-- Prove2me | Theorems.hex_4e.hex_27.Thm_Gleason_parallelSup_le_parallelInf
-- name    : Gleason.parallelSup_le_parallelInf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:46:48.08778+00:00
-- url     : https://prove2.me/theorems/4e27ff15-1db6-482b-8f59-335ca0dcc9f8
-- title:
--   Gleason: parallel Sup le parallel Inf
-- statement:
--   **The parallels are interlaced:** for `l < l'`, every value on the `l`-th parallel is at
--   most every value on the `l'`-th.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L351-L360
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/SimpleFrame.lean#L351-L360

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

theorem Gleason.parallelSup_le_parallelInf (hp : ‖p‖ = 1)
    (hmono : ∀ s t : EuclideanSpace ℝ (Fin 3), s ∈ northern p → t ∈ northern p →
      latitude p s < latitude p t → f s ≤ f t)
    {l' : ℝ} (hl : 0 ≤ l) (hl' : l' ≤ 1) (hll' : l < l') :
    parallelSup p f l ≤ parallelInf p f l' := by sorry

-- Prove2me | Theorems.hex_4d.hex_5a.Thm_PaperI_le_fracPackingNumber
-- name    : PaperI.le_fracPackingNumber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:45:00.59693+00:00
-- url     : https://prove2.me/theorems/4d5aed70-1d04-406a-9aba-2ef4de8994a7
-- title:
--   Paper I: le frac Packing Number
-- statement:
--   Every packing value is at most `ν₃*(G)`.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L184-L188
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L184-L188

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem PaperI.le_fracPackingNumber {w : Finset V → ℝ} (hw : IsFracTrianglePacking G w) :
    ∑ t ∈ G.cliqueFinset 3, w t ≤ fracPackingNumber G := by sorry

-- Prove2me | Theorems.hex_c5.hex_07.Thm_PaperI_packing_le_cover
-- name    : PaperI.packing_le_cover
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:45:05.254622+00:00
-- url     : https://prove2.me/theorems/c5076318-ba21-46fa-b26e-3225f41eab66
-- title:
--   Paper I: packing le cover
-- statement:
--   Weak duality: every packing value is at most every cover value.
--
--   Source: https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L84-L102
-- source:
--   https://github.com/jtraverso/erdos81-fractional-split-profiles/blob/f8690bcba57bddc5deefd8626f5b07e0d63e6086/ErdosPaperI/SimpleGraphBridge.lean#L84-L102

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

theorem PaperI.packing_le_cover {w : Finset V → ℝ} {y : Sym2 V → ℝ} (hw : IsFracTrianglePacking G w)
    (hy : IsFracTriangleCover G y) : ∑ t ∈ G.cliqueFinset 3, w t ≤ ∑ e, y e := by sorry

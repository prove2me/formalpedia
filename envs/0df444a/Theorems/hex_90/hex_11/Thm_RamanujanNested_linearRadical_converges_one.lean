-- Prove2me | Theorems.hex_90.hex_11.Thm_RamanujanNested_linearRadical_converges_one
-- name    : RamanujanNested.linearRadical_converges_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:56:14.888858+00:00
-- url     : https://prove2.me/theorems/901150f8-7456-5c16-b1ed-ce2264c52b1d
-- title:
--   Ramanujan Nested: linear Radical converges one
-- statement:
--   Sanity check: at `m = 1`, this specializes to exactly
--   `classicalRadical_converges`'s conclusion, confirming `LinearChain.lean`
--   genuinely generalizes `UnboundedChain.lean` rather than duplicating it.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChain.lean#L133-L136
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChain.lean#L133-L136

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.linearRadical_converges_one {N : ℝ} (hN : 2 ≤ N) :
    ∃ L : ℝ, Tendsto (truncRadical (classicalCoeff N)) atTop (𝓝 L) ∧ L ≤ N := by sorry

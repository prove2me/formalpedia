-- Prove2me | Theorems.hex_97.hex_27.Thm_RamanujanNested_tightShift_sq_eq
-- name    : RamanujanNested.tightShift_sq_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:57:14.639043+00:00
-- url     : https://prove2.me/theorems/9727ab70-b4a6-4fe7-a933-c1c28d3e8ff0
-- title:
--   Ramanujan Nested: tight Shift sq eq
-- statement:
--   The defining algebraic identity, unconditional in `m`: follows purely
--   from `Real.sqrt (5m²+4) ^ 2 = 5m²+4` (valid since `5m²+4 ≥ 0` always) by
--   straightforward expansion.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean#L59-L64
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean#L59-L64

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.tightShift_sq_eq (m : ℝ) :
    (tightShift m) ^ 2 + 3 * m * (tightShift m) + m ^ 2 = 1 := by sorry

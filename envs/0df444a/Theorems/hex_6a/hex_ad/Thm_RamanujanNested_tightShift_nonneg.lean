-- Prove2me | Theorems.hex_6a.hex_ad.Thm_RamanujanNested_tightShift_nonneg
-- name    : RamanujanNested.tightShift_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:57:11.138351+00:00
-- url     : https://prove2.me/theorems/6aadf72d-31a5-5377-8a02-e6d936d764ed
-- title:
--   Ramanujan Nested: tight Shift nonneg
-- statement:
--   `s(m) ≥ 0` exactly when `m ≤ 1`: comparing `(3m)² = 9m² ≤ 5m²+4` (which
--   holds iff `m² ≤ 1`, i.e. `m ≤ 1` together with `m ≥ -1`, but for `m ≤ 0` the
--   bound `3m ≤ 0 ≤ √(5m²+4)` is immediate anyway) against `√(5m²+4)`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean#L69-L80
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean#L69-L80

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.tightShift_nonneg {m : ℝ} (hm1 : m ≤ 1) : 0 ≤ tightShift m := by sorry

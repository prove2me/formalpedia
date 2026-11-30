-- Prove2me | Theorems.hex_4a.hex_43.Thm_RamanujanNested_tightShift_seed_le
-- name    : RamanujanNested.tightShift_seed_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:57:21.618053+00:00
-- url     : https://prove2.me/theorems/4a438c0f-0571-4029-a159-e161264c4280
-- title:
--   Ramanujan Nested: tight Shift seed le
-- statement:
--   Needed so the canonical seed `T = 1` satisfies `T ≤ N + tightShift m`
--   whenever `N ≥ 2m`: at the worst case `N = 2m`, this says
--   `1 ≤ 2m + tightShift m`, i.e. `√(5m²+4) ≥ 2-m` — true because squaring both
--   (nonnegative, for `0 < m ≤ 1`) sides gives `5m²+4 ≥ (2-m)² = 4-4m+m²`, i.e.
--   `4m²+4m ≥ 0`, true for `m > 0`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean#L97-L104
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean#L97-L104

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.tightShift_seed_le {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) :
    1 ≤ 2 * m + tightShift m := by sorry

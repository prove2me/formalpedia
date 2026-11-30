-- Prove2me | Theorems.hex_c1.hex_8b.Thm_RamanujanNested_classicalRadical_converges
-- name    : RamanujanNested.classicalRadical_converges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:53:35.584242+00:00
-- url     : https://prove2.me/theorems/c18bff85-4630-4c9e-ada6-7fd5ecca7137
-- title:
--   Ramanujan Nested: classical Radical converges
-- statement:
--   **The existence-of-limit result.** For target `N ≥ 2` (matching
--   `IdentityChain.lean`'s own hypothesis), the classical-type radical
--   `truncRadical (classicalCoeff N)` — an UNBOUNDED coefficient family, outside
--   `Bounds.lean`'s reach — converges to a finite limit `L`, and `L ≤ N`. This is
--   new: Section 4.1 as stated does not cover this family at all. `L = N`
--   exactly is proven separately, in `HerschfeldClosure.lean`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/UnboundedChain.lean#L185-L200
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/UnboundedChain.lean#L185-L200

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_5f.hex_11.Def_RamanujanNested_Monotone
public import Definitions.hex_bc.hex_ff.Def_RamanujanNested_IdentityChain
public import Mathlib
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.classicalRadical_converges {N : ℝ} (hN : 2 ≤ N) :
    ∃ L : ℝ, Tendsto (truncRadical (classicalCoeff N)) atTop (𝓝 L) ∧ L ≤ N := by sorry

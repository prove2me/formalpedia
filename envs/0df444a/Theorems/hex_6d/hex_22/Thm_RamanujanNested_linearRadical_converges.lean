-- Prove2me | Theorems.hex_6d.hex_22.Thm_RamanujanNested_linearRadical_converges
-- name    : RamanujanNested.linearRadical_converges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:54:59.477362+00:00
-- url     : https://prove2.me/theorems/6d22b8a4-de39-5695-bbda-d4357e69d3b2
-- title:
--   Ramanujan Nested: linear Radical converges
-- statement:
--   **Existence of a limit for any slope `m ≥ 1`.** Generalizes
--   `classicalRadical_converges` (`UnboundedChain.lean`, the case `m = 1`) to the
--   whole family of slopes `m ≥ 1`. As there, this gives existence and an upper
--   bound `L ≤ N`, not the exact value of `L`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChain.lean#L111-L128
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChain.lean#L111-L128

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

theorem RamanujanNested.linearRadical_converges {m N : ℝ} (hm : 1 ≤ m) (hN : 2 * m ≤ N) :
    ∃ L : ℝ, Tendsto (truncRadical (linearCoeff m N)) atTop (𝓝 L) ∧ L ≤ N := by sorry

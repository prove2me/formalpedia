-- Prove2me | Theorems.hex_c2.hex_dd.Thm_RamanujanNested_linearRadical_converges_general
-- name    : RamanujanNested.linearRadical_converges_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:57:12.551038+00:00
-- url     : https://prove2.me/theorems/c2dd2876-891d-4044-a65a-a161992a59fa
-- title:
--   Ramanujan Nested: linear Radical converges general
-- statement:
--   **Existence of a limit for EVERY positive slope `m > 0`.** Closes the gap
--   `LinearChain.lean` left open for `0 < m < 1`. Gives the looser bound `L ≤ N+1`
--   rather than `L ≤ N` — use `linearRadical_converges` instead whenever `m ≥ 1`
--   is known, for the tighter bound.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainGeneral.lean#L89-L106
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainGeneral.lean#L89-L106

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Mathlib
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.linearRadical_converges_general {m N : ℝ} (hm : 0 < m) (hN : 2 * m ≤ N) :
    ∃ L : ℝ, Tendsto (truncRadical (linearCoeff m N)) atTop (𝓝 L) ∧ L ≤ N + 1 := by sorry

-- Prove2me | Theorems.hex_5e.hex_b7.Thm_RamanujanNested_linearRadical_converges_tight
-- name    : RamanujanNested.linearRadical_converges_tight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:07:51.334198+00:00
-- url     : https://prove2.me/theorems/5eb7abfc-646a-4fa6-ae69-e56e52569a18
-- title:
--   Ramanujan Nested: linear Radical converges tight
-- statement:
--   **Existence of a limit, tight bound, for every `0 < m ≤ 1`.** Combined
--   with `LinearChain.lean`'s `linearRadical_converges` (for `m ≥ 1`), this gives
--   the tightest bound this technique provides across the ENTIRE positive-slope
--   range, with no remaining gap.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean#L170-L187
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTight.lean#L170-L187

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_b9.hex_62.Def_RamanujanNested_LinearChainGeneral
public import Mathlib
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.linearRadical_converges_tight {m N : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hN : 2 * m ≤ N) :
    ∃ L : ℝ, Tendsto (truncRadical (linearCoeff m N)) atTop (𝓝 L) ∧ L ≤ N + tightShift m := by sorry

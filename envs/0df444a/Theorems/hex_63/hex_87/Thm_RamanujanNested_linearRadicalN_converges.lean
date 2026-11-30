-- Prove2me | Theorems.hex_63.hex_87.Thm_RamanujanNested_linearRadicalN_converges
-- name    : RamanujanNested.linearRadicalN_converges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:09:48.591285+00:00
-- url     : https://prove2.me/theorems/6387c3f2-00c7-5e75-8ef8-7f9b917273f8
-- title:
--   Ramanujan Nested: linear Radical N converges
-- statement:
--   **Existence of a limit for any slope `m ≥ 1`, at any root order `n ≥ 2`.**
--   Generalizes `linearRadical_converges` (`LinearChain.lean`, root order `2`) to
--   every root order at once. As there, this gives existence and an upper bound
--   `L ≤ N`, not the exact value of `L`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainNthRoot.lean#L96-L114
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainNthRoot.lean#L96-L114

module
public import Definitions.hex_07.hex_3c.Def_RamanujanNested_LinearChain
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_1c.hex_70.Def_RamanujanNested_LinearChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.linearRadicalN_converges {n : ℕ} (hn : 2 ≤ n) {m N : ℝ} (hm : 1 ≤ m)
    (hN : 2 * m ≤ N) :
    ∃ L : ℝ, Tendsto (fun d => rollUpN n (linearCoeff m N) 1 d) atTop (𝓝 L) ∧ L ≤ N := by sorry

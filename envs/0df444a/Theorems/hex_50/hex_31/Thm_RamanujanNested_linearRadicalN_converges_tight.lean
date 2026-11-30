-- Prove2me | Theorems.hex_50.hex_31.Thm_RamanujanNested_linearRadicalN_converges_tight
-- name    : RamanujanNested.linearRadicalN_converges_tight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:25:06.939711+00:00
-- url     : https://prove2.me/theorems/50310863-f675-572b-97af-7b81fd6e9347
-- title:
--   Ramanujan Nested: linear Radical N converges tight
-- statement:
--   **Existence of a limit, tight bound, for `0 < m ≤ 1`, at any root order.**
--   Generalizes `linearRadical_converges_tight` (`LinearChainTight.lean`, root
--   order `2`) to every root order at once.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTightNthRoot.lean#L104-L123
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/LinearChainTightNthRoot.lean#L104-L123

module
public import Definitions.hex_dc.hex_5a.Def_RamanujanNested_LinearChainTight
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_2b.hex_ad.Def_RamanujanNested_LinearChainTightNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.linearRadicalN_converges_tight {n : ℕ} (hn : 2 ≤ n) {m N : ℝ} (hm : 0 < m)
    (hm1 : m ≤ 1) (hN : 2 * m ≤ N) :
    ∃ L : ℝ, Tendsto (fun d => rollUpN n (linearCoeff m N) 1 d) atTop (𝓝 L) ∧
      L ≤ N + tightShift m := by sorry

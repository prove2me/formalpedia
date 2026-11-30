-- Prove2me | Theorems.hex_a4.hex_5c.Thm_RamanujanNested_primeRadicalN_converges
-- name    : RamanujanNested.primeRadicalN_converges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:59:20.507139+00:00
-- url     : https://prove2.me/theorems/a45c8eea-b3ad-5eba-a979-08af2b724474
-- title:
--   Ramanujan Nested: prime Radical N converges
-- statement:
--   **Existence of a limit for `a_k = p_k`, at any root order `n ≥ 2`.**
--   Generalizes `primeRadical_converges` (`PrimeChain.lean`, root order `2`) to
--   every root order at once.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChainNthRoot.lean#L125-L136
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/PrimeChainNthRoot.lean#L125-L136

module
public import Definitions.hex_c4.hex_e1.Def_RamanujanNested_PrimeChain
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_a5.hex_61.Def_RamanujanNested_PrimeChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.primeRadicalN_converges (n : ℕ) (hn : 2 ≤ n) :
    ∃ L : ℝ, Tendsto (fun d => rollUpN n primeCoeff 1 d) atTop (𝓝 L) ∧ L ≤ 17 := by sorry

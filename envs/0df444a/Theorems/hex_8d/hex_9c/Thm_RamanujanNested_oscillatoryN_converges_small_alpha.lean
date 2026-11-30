-- Prove2me | Theorems.hex_8d.hex_9c.Thm_RamanujanNested_oscillatoryN_converges_small_alpha
-- name    : RamanujanNested.oscillatoryN_converges_small_alpha
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:59:36.108751+00:00
-- url     : https://prove2.me/theorems/8d9c6a7c-2646-546d-8d5b-1d61695048b4
-- title:
--   Ramanujan Nested: oscillatory N converges small alpha
-- statement:
--   **Convergence of the oscillatory family, small amplitude, any root order.**
--   Generalizes `oscillatory_converges_small_alpha` (root order `2`) to any fixed
--   `n ≥ 2`.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/OscillatoryNthRoot.lean#L24-L32
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/OscillatoryNthRoot.lean#L24-L32

module
public import Definitions.hex_14.hex_cc.Def_RamanujanNested_Oscillatory
public import Definitions.hex_f6.hex_4d.Def_RamanujanNested_NthRootChain
public import Mathlib
public import Definitions.hex_58.hex_6a.Def_RamanujanNested_OscillatoryNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.oscillatoryN_converges_small_alpha (n : ℕ) (hn : 2 ≤ n) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    ∃ L : ℝ, Filter.Tendsto (fun d => rollUpN n (oscillatoryCoeff α) 1 d)
      Filter.atTop (nhds L) := by sorry

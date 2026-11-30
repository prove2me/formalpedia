-- Prove2me | Theorems.hex_50.hex_85.Thm_RamanujanNested_oscillatory_converges_small_alpha
-- name    : RamanujanNested.oscillatory_converges_small_alpha
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:58:13.362196+00:00
-- url     : https://prove2.me/theorems/50859e1c-b90a-471f-b91a-71168d7a762a
-- title:
--   Ramanujan Nested: oscillatory converges small alpha
-- statement:
--   For `0 ≤ α ≤ 1`, `a_k ≥ 1 - α ≥ 0`, so the simple (no-negative-coefficient)
--   machinery already gives convergence — Lemma 1 isn't needed in this regime.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Oscillatory.lean#L47-L53
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/Oscillatory.lean#L47-L53

module
public import Definitions.hex_8c.hex_dc.Def_RamanujanNested_ControlledNegative
public import Definitions.hex_a7.hex_ad.Def_RamanujanNested_Convergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Definitions.hex_14.hex_cc.Def_RamanujanNested_Oscillatory
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.oscillatory_converges_small_alpha {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ L : ℝ, Filter.Tendsto (truncRadical (oscillatoryCoeff α)) Filter.atTop (nhds L) := by sorry

-- Prove2me | Theorems.hex_5d.hex_65.Thm_BraidLogConcavityCore_sumRange_sub
-- name    : BraidLogConcavityCore.sumRange_sub
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:02:06.723766+00:00
-- url     : https://prove2.me/theorems/5d650553-c95d-59b1-9f9f-842c541daad2
-- title:
--   Sum Range sub (ARR-2026-5ZPFJFNXYV9PVBDN)
-- statement:
--   Formalized theorem `BraidLogConcavityCore.sumRange_sub` from **Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions** (`ARR-2026-5ZPFJFNXYV9PVBDN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BraidLogConcavityCore.lean` (`ARR-2026-5ZPFJFNXYV9PVBDN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions", AIRR.SCIENCE record ARR-2026-5ZPFJFNXYV9PVBDN, https://airr.science/papers/ARR-2026-5ZPFJFNXYV9PVBDN/ (DOI: 10.5281/zenodo.24647841) — src/lean/BraidLogConcavityCore.lean#L133-L139

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem BraidLogConcavityCore.sumRange_sub (f g : Nat → Int) :
    ∀ n : Nat, sumRange (fun i => f i - g i) n = sumRange f n - sumRange g n := by sorry

-- Prove2me | Theorems.hex_ab.hex_5e.Thm_BraidLogConcavityCore_sumRange_add
-- name    : BraidLogConcavityCore.sumRange_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:01:57.989904+00:00
-- url     : https://prove2.me/theorems/ab5e1214-a511-510a-a52f-0200a91bdacf
-- title:
--   Sum Range add (ARR-2026-5ZPFJFNXYV9PVBDN)
-- statement:
--   Formalized theorem `BraidLogConcavityCore.sumRange_add` from **Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions** (`ARR-2026-5ZPFJFNXYV9PVBDN`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BraidLogConcavityCore.lean` (`ARR-2026-5ZPFJFNXYV9PVBDN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions", AIRR.SCIENCE record ARR-2026-5ZPFJFNXYV9PVBDN, https://airr.science/papers/ARR-2026-5ZPFJFNXYV9PVBDN/ (DOI: 10.5281/zenodo.24647841) — src/lean/BraidLogConcavityCore.lean#L125-L131

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem BraidLogConcavityCore.sumRange_add (f g : Nat → Int) :
    ∀ n : Nat, sumRange (fun i => f i + g i) n = sumRange f n + sumRange g n := by sorry

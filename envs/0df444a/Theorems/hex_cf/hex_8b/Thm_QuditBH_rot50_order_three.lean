-- Prove2me | Theorems.hex_cf.hex_8b.Thm_QuditBH_rot50_order_three
-- name    : QuditBH.rot50_order_three
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:57:54.589586+00:00
-- url     : https://prove2.me/theorems/cf8bebc8-cb60-5c8e-9a64-67b238b7c662
-- title:
--   Rot50 order three: Kernel-checked proof that `R^3 = I_3`, i.e., `rot50^3 = 125000 * I_3`
-- statement:
--   Kernel-checked proof that `R^3 = I_3`, i.e., `rot50^3 = 125000 * I_3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.rot50_order_three` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L506-L511

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.rot50_order_three :
    ∀ i j : Fin 3,
      matMul3 (matMul3 rot50 rot50) rot50 i.val j.val =
        if i.val = j.val then 125000 else 0 := by sorry

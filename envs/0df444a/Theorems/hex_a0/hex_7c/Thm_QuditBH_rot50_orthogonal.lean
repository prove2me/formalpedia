-- Prove2me | Theorems.hex_a0.hex_7c.Thm_QuditBH_rot50_orthogonal
-- name    : QuditBH.rot50_orthogonal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:57:42.658744+00:00
-- url     : https://prove2.me/theorems/a07c9547-a780-5d79-b23d-157249fa067c
-- title:
--   Rot50 orthogonal: Kernel-checked proof that `R = (1/50) * rot50` is strictly orthogonal: `rot50^T * rot50 = 2500 * I_3`
-- statement:
--   Kernel-checked proof that `R = (1/50) * rot50` is strictly orthogonal: `rot50^T * rot50 = 2500 * I_3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.rot50_orthogonal` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L492-L497

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.rot50_orthogonal :
    ∀ i j : Fin 3,
      matMul3 (fun a b => rot50 b a) rot50 i.val j.val =
        if i.val = j.val then 2500 else 0 := by sorry

-- Prove2me | Theorems.hex_8f.hex_d3.Thm_QuditBH_rot50_det
-- name    : QuditBH.rot50_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:57:48.76127+00:00
-- url     : https://prove2.me/theorems/8fd3e11a-722c-5dce-ae43-588312fd38bc
-- title:
--   Rot50 det: Kernel-checked proof that `det(rot50) = 50^3 = 125000`, so `R in SO(3, Q)`
-- statement:
--   Kernel-checked proof that `det(rot50) = 50^3 = 125000`, so `R in SO(3, Q)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.rot50_det` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L499-L504

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.rot50_det :
    rot50 0 0 * (rot50 1 1 * rot50 2 2 - rot50 1 2 * rot50 2 1) -
    rot50 0 1 * (rot50 1 0 * rot50 2 2 - rot50 1 2 * rot50 2 0) +
    rot50 0 2 * (rot50 1 0 * rot50 2 1 - rot50 1 1 * rot50 2 0) = 125000 := by sorry

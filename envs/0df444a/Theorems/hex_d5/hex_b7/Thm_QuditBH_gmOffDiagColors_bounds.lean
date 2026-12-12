-- Prove2me | Theorems.hex_d5.hex_b7.Thm_QuditBH_gmOffDiagColors_bounds
-- name    : QuditBH.gmOffDiagColors_bounds
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:56:21.592705+00:00
-- url     : https://prove2.me/theorems/d5b77e3d-7a10-56b2-a0ba-17b3398fc980
-- title:
--   Gm Off Diag Colors bounds: Universal linear-in-`K` bounds `2 <= m_K <= 2K` for all `K >= 2`
-- statement:
--   Universal linear-in-`K` bounds `2 <= m_K <= 2K` for all `K >= 2`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.gmOffDiagColors_bounds` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L150-L154

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.gmOffDiagColors_bounds (K : Nat) (hK : 2 <= K) :
    2 <= gmOffDiagColors K ∧ gmOffDiagColors K <= 2 * K := by sorry

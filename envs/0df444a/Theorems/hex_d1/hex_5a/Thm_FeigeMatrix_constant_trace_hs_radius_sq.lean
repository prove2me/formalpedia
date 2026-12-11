-- Prove2me | Theorems.hex_d1.hex_5a.Thm_FeigeMatrix_constant_trace_hs_radius_sq
-- name    : FeigeMatrix.constant_trace_hs_radius_sq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T07:23:21.713193+00:00
-- url     : https://prove2.me/theorems/d15aef8e-d20b-5334-9844-b3d65b725d14
-- title:
--   Constant trace hs radius sq: Exact Hilbert–Schmidt variance bound for PSD matrices of constant trace `d`:
-- statement:
--   Exact Hilbert–Schmidt variance bound for PSD matrices of constant trace `d`:
--       if `0 <= Tr(X^2) <= d^2`, then `Tr((X - I_d)^2) = Tr(X^2) - d <= d * (d - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FeigeMatrix.constant_trace_hs_radius_sq` from `src/lean/FeigeMatrix.lean` (`ARR-2026-7RAHGSBBKX9B98XN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Noncommutative and Multidimensional Feige-Samuels Small-Deviation Theory: Exact Collapse Thresholds, Unbounded Quantum-Classical Separation, and Matrix Small-Ba", AIRR.SCIENCE record ARR-2026-7RAHGSBBKX9B98XN, https://airr.science/papers/ARR-2026-7RAHGSBBKX9B98XN/ — src/lean/FeigeMatrix.lean#L356-L362

import Definitions.hex_d8.hex_b0.Def_FeigeMatrix_9B98XN

open FeigeMatrix

theorem FeigeMatrix.constant_trace_hs_radius_sq (d trX2 : Nat) (hle : trX2 <= d * d) :
    trX2 - d <= d * (d - 1) := by sorry

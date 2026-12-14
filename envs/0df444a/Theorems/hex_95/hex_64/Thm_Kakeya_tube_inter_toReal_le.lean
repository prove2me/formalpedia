-- Prove2me | Theorems.hex_95.hex_64.Thm_Kakeya_tube_inter_toReal_le
-- name    : Kakeya.tube_inter_toReal_le
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:43:50.257968+00:00
-- url     : https://prove2.me/theorems/9564862b-9e21-5368-bb01-8593114b5593
-- title:
--   tube inter toReal le — Pointwise tube intersection, measured in terms of the *ordinary* index distance
-- statement:
--   Pointwise tube intersection, measured in terms of the *ordinary* index distance.
--
--   **Formalization Note** This is the `Kakeya.tube_inter_toReal_le` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/RowSum.lean`, lines 17–96. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/RowSum.lean

The row-sum bound for the tube matrix: for the `N` equally spaced directions `πi/N`, the total
length of the intersections of a fixed tube with all the others is `≲ h²N(1+log N)`.
This is the input to the Schur bound for the Kakeya operator.
-/
import Mathlib
import Definitions.hex_e8.hex_95.Def_Kakeya_Strip_Defs
import Definitions.hex_15.hex_8b.Def_Kakeya_Tube_Defs


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

lemma Kakeya.tube_inter_toReal_le {N : ℕ} (hN : 0 < N) {h : ℝ} (hh : 0 < h)
    {i j : Fin N} (hij : i ≠ j) (a b : Fin 2 → ℝ) :
    (volume (tube h (Real.pi * (i : ℝ) / N) a ∩ tube h (Real.pi * (j : ℝ) / N) b)).toReal
      ≤ 4 * h ^ 2 * N * (1 / |(j : ℝ) - (i : ℝ)| + 1 / ((N : ℝ) - |(j : ℝ) - (i : ℝ)|)) := by sorry

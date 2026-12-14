-- Prove2me | Theorems.hex_60.hex_2b.Thm_Kakeya_mem_rect_iff
-- name    : Kakeya.mem_rect_iff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T13:39:18.181169+00:00
-- url     : https://prove2.me/theorems/602b3f93-8a99-5f51-ab2c-c5200a0a637a
-- title:
--   mem rect iff — mem rect iff
-- statement:
--   For real $h$ and $v\in\mathbb R^2$, characterize membership in the rectangle `rect h` by $|v_0|\le1/2$ and $|v_1|\le h$.
--
--   **Formalization Note** This is the `Kakeya.mem_rect_iff` component of the supplied planar Kakeya development; the formal statement retains its full source hypotheses and normalization.
-- source:
--   Supplied local Lean development `Kakeya/Tube.lean`, lines 125–139. Exact source bytes are recorded in the private migration manifest. Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

/-
Kakeya/Tube.lean

Thin tubes in `ℝ² = Fin 2 → ℝ`: the rotation, the standard rectangle, the tube, its measure,
its containment in a strip, and (below) the two-tube intersection bound.
-/
import Mathlib
import Definitions.hex_15.hex_8b.Def_Kakeya_Tube_Defs


open scoped MeasureTheory ENNReal NNReal Topology
open MeasureTheory Set Topology

lemma Kakeya.mem_rect_iff (h : ℝ) (v : Fin 2 → ℝ) :
    v ∈ rect h ↔ |v 0| ≤ 1 / 2 ∧ |v 1| ≤ h := by sorry

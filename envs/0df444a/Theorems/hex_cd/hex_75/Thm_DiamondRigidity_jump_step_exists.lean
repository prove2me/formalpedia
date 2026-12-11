-- Prove2me | Theorems.hex_cd.hex_75.Thm_DiamondRigidity_jump_step_exists
-- name    : DiamondRigidity.jump_step_exists
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:40:04.843966+00:00
-- url     : https://prove2.me/theorems/cd751294-adc6-54f5-ab9c-3051223c3c46
-- title:
--   Jump step exists: **Unconditional Hypergrid Jump-Step Existence Theorem (All `∏_{i=1}^n [t_i]`):**
-- statement:
--   **Unconditional Hypergrid Jump-Step Existence Theorem (All `∏_{i=1}^n [t_i]`):**
--     In ANY diamond-saturated family `F ⊆ ∏_{i=1}^n [t_i]` with `0 ∈ F` (and `dims j ≥ 1`),
--     for EVERY coordinate `i : Fin n` and EVERY threshold `1 ≤ r < dims i`, there exists
--     `u ∈ F` with `u i < r` and `setCoord u i r ∈ F`!
--     Proof: apply saturation to the axis point `r · e_i` (which has only `0` or smaller
--     axis points below it, so if `r · e_i ∉ F` it must lie below some `d ∈ F`, giving a
--     crossing pair `(0, d)` or `(axis, d)` and invoking `jump_step_from_crossing`!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DiamondRigidity.jump_step_exists` from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L508-L587

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.jump_step_exists {n : Nat} {dims : Fin n → Nat}
    {F : GridPt n → Prop} (hFdec : ∀ x, Decidable (F x))
    (hsat : DiamondSaturated (gridPoset n) (InGrid dims) F)
    (h0F : F (gridZero n)) (hdims : ∀ j, 0 < dims j)
    (i : Fin n) (r : Nat) (hr1 : 1 ≤ r) (hr2 : r < dims i) :
    ∃ u : GridPt n, F u ∧ F (setCoord u i r) ∧ u i < r := by sorry

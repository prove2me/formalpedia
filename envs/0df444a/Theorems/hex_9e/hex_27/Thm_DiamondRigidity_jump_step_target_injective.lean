-- Prove2me | Theorems.hex_9e.hex_27.Thm_DiamondRigidity_jump_step_target_injective
-- name    : DiamondRigidity.jump_step_target_injective
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:39:52.701761+00:00
-- url     : https://prove2.me/theorems/9e276cbc-6a8b-53e3-b0aa-9818ac2cab1e
-- title:
--   Jump step target injective: **Jump-Step Injection Theorem (Core of Theorem 1.2(a) — All Mixed Hypergrids):**
-- statement:
--   **Jump-Step Injection Theorem (Core of Theorem 1.2(a) — All Mixed Hypergrids):**
--     If `0 ∈ F` is diamond-free in `∏_{i=1}^n [t_i]`, and two single-coordinate jumps
--     `setCoord u i r = setCoord u' i' r' ∈ F` (with `u, u' ∈ F`, `u i < r`, `u' i' < r'`)
--     land on the SAME vertex `w ∈ F \ {0}`, then `i = i'` and `r = r'`!
--     Thus the jump-step map `(i, r) ↦ w ∈ F \ {0}` is injective across ALL `R = ∑(t_i - 1)`
--     thresholds, unconditionally proving `|F| ≥ R + 1` for every mixed hypergrid!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DiamondRigidity.jump_step_target_injective` from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L356-L399

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.jump_step_target_injective {n : Nat} {dims : Fin n → Nat} {F : GridPt n → Prop}
    (hU : ∀ x, F x → InGrid dims x) (h0F : F (gridZero n))
    (hdf : DiamondFree (gridPoset n) F)
    {u u' : GridPt n} {i i' : Fin n} {r r' : Nat}
    (huF : F u) (hu'F : F u') (hwF : F (setCoord u i r))
    (hur : u i < r) (hu'r' : u' i' < r')
    (heq : setCoord u i r = setCoord u' i' r') : i = i' ∧ r = r' := by sorry

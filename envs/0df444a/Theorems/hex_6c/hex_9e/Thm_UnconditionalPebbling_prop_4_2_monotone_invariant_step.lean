-- Prove2me | Theorems.hex_6c.hex_9e.Thm_UnconditionalPebbling_prop_4_2_monotone_invariant_step
-- name    : UnconditionalPebbling.prop_4_2_monotone_invariant_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:56:38.791093+00:00
-- url     : https://prove2.me/theorems/6c9e8742-6657-52f9-bff1-3c7d707f0282
-- title:
--   Prop 4 2 monotone invariant step (ARR-2026-59118F8JZ78EJRFV)
-- statement:
--   Formalized theorem `UnconditionalPebbling.prop_4_2_monotone_invariant_step` from **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L839-L885

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.prop_4_2_monotone_invariant_step {n : Nat} {G : SimpleGraph n}
    (I : Nat → Bool) (hind : ∀ u v, u < n → v < n → G.adj u v → I u = true → I v = false)
    {c c' : Config} (hs : PebStep G c c') :
    indepWeight n I c' + 3 * evenInI n I c' ≤ indepWeight n I c + 3 * evenInI n I c := by sorry

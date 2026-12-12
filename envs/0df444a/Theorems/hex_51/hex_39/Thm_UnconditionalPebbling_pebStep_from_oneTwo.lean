-- Prove2me | Theorems.hex_51.hex_39.Thm_UnconditionalPebbling_pebStep_from_oneTwo
-- name    : UnconditionalPebbling.pebStep_from_oneTwo
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:54:47.493602+00:00
-- url     : https://prove2.me/theorems/5139243d-32f1-50d2-9285-8adc7d80345f
-- title:
--   Peb Step from one Two (ARR-2026-59118F8JZ78EJRFV)
-- statement:
--   Formalized theorem `UnconditionalPebbling.pebStep_from_oneTwo` from **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L1133-L1168

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.pebStep_from_oneTwo {n : Nat} {G : SimpleGraph n} {c c' : Config} {cur : Nat}
    (h12 : IsOneTwoState n c cur) (hs : PebStep G c c') :
    hs.u = cur ∧
    ((c hs.v = 1 ∧ IsOneTwoState n c' hs.v ∧ c' cur = 0) ∨
     (c hs.v = 0 ∧ ∀ i, i < n → c' i ≤ 1)) := by sorry

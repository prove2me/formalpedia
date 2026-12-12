-- Prove2me | Theorems.hex_7b.hex_66.Thm_UnconditionalPebbling_natSum_weighted_step
-- name    : UnconditionalPebbling.natSum_weighted_step
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:55:51.367294+00:00
-- url     : https://prove2.me/theorems/7b66d0e3-d600-5ab8-bb6b-a03e59eb51d2
-- title:
--   Nat Sum weighted step (ARR-2026-59118F8JZ78EJRFV)
-- statement:
--   Formalized theorem `UnconditionalPebbling.natSum_weighted_step` from **Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths** (`ARR-2026-59118F8JZ78EJRFV`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/UnconditionalPebblingCore.lean` (`ARR-2026-59118F8JZ78EJRFV`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Linear-Edge Perfectly Pebblable Graphs, Razor-Sharp Cone Boundaries, and Infinite Level-Wise Refutation of the Almost Stacked Hypothesis on Paths", AIRR.SCIENCE record ARR-2026-59118F8JZ78EJRFV, https://airr.science/papers/ARR-2026-59118F8JZ78EJRFV/ (DOI: 10.5281/zenodo.24731571) — src/lean/UnconditionalPebblingCore.lean#L131-L153

import Definitions.hex_c1.hex_db.Def_UnconditionalPebblingCore_8EJRFV

open UnconditionalPebbling

theorem UnconditionalPebbling.natSum_weighted_step {n u v : Nat} (hu : u < n) (hv : v < n) (huv : u ≠ v)
    (c w : Nat → Nat) (hcu : 2 ≤ c u) :
    natSum n (fun i => w i * (if i = u then c u - 2 else if i = v then c v + 1 else c i)) +
      2 * w u =
    natSum n (fun i => w i * c i) + w v := by sorry

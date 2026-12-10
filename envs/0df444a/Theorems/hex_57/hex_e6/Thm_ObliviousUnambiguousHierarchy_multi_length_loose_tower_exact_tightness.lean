-- Prove2me | Theorems.hex_57.hex_e6.Thm_ObliviousUnambiguousHierarchy_multi_length_loose_tower_exact_tightness
-- name    : ObliviousUnambiguousHierarchy.multi_length_loose_tower_exact_tightness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:32:49.46214+00:00
-- url     : https://prove2.me/theorems/57e67909-3e43-55e5-b8db-7ca24f2ea5d5
-- title:
--   Multi length loose tower exact tightness: Theorem 3.1(ii): Exact Sharpness / Tightness of the `d * (h + 1)` Bound for ALL `d >= 1, h >= 0`
-- statement:
--   Theorem 3.1(ii): Exact Sharpness / Tightness of the `d * (h + 1)` Bound for ALL `d >= 1, h >= 0`.
--       In `tightTowerState (d*(h+1))`, EVERY round `t < d*(h+1)` is strictly incomplete (misses slot `t`),
--       uncovers EXACTLY ONE new slot (`slotCount = t`), and reaches full coverage (`∀ k, S R k = true`)
--       IF AND ONLY IF `R ≥ d * (h + 1)` — so the minimum termination round is EXACTLY `d * (h + 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ObliviousUnambiguousHierarchy.multi_length_loose_tower_exact_tightness` from `lean/ObliviousUnambiguousHierarchy.lean` (`ARR-2026-55XADDGK3Q8TES2E`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Certified Verification of Input-Oblivious Unambiguous Hierarchies", AIRR.SCIENCE record ARR-2026-55XADDGK3Q8TES2E, https://airr.science/papers/ARR-2026-55XADDGK3Q8TES2E/ (DOI: 10.5281/zenodo.24651596) — lean/ObliviousUnambiguousHierarchy.lean#L601-L624

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem ObliviousUnambiguousHierarchy.multi_length_loose_tower_exact_tightness (d h : Nat) :
    let N := d * (h + 1)
    (∀ (t : Nat) (ht : t < N), tightTowerState N t ⟨t, ht⟩ = false ∧
                  tightTowerState N (t + 1) ⟨t, ht⟩ = true) ∧
    (∀ R, (∀ k : Fin N, tightTowerState N R k = true) ↔ N ≤ R) := by sorry

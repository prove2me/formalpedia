-- Prove2me | Theorems.hex_84.hex_07.Thm_DiamondRigidity_pillar_b_case2_bound
-- name    : DiamondRigidity.pillar_b_case2_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:38:22.189006+00:00
-- url     : https://prove2.me/theorems/8407e94e-cee3-5067-8951-b11597c3653b
-- title:
--   Pillar b case2 bound: **Pillar B Case 2 (`W ≠ ∅`) Forest-Component Closure Core:**
-- statement:
--   **Pillar B Case 2 (`W ≠ ∅`) Forest-Component Closure Core:**
--     With `|F1| + |A| ≥ n + 1 - w`, `|F2| = w + t`, `c_hit ≤ t`, `a_in ≤ 1`,
--     and `x_ext ≥ 1` always, PLUS `x_ext ≥ 2` whenever `c_hit = t` (because every
--     component hits `F1 ⊆ G(B)` so every vertex of `F2` lies below `G(B)`, forcing
--     `X ∩ F2 = ∅` and `|X| ≥ 2` by `no_unique_maximal_below_missing`):
--     in every case `|F| ≥ n + 2`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DiamondRigidity.pillar_b_case2_bound` from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L632-L664

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.pillar_b_case2_bound (n w t c_hit a_in x_ext f1_plus_a fsize : Nat)
    (hf1a : f1_plus_a + w ≥ n + 1)
    (hchit_le : c_hit ≤ t)
    (hain_le : a_in ≤ 1)
    (hx1 : x_ext ≥ 1)
    (hx2 : c_hit = t → x_ext ≥ 2)
    (hf : fsize + c_hit + a_in ≥ f1_plus_a + w + t + x_ext) :
    fsize ≥ n + 2 := by sorry

-- Prove2me | Theorems.hex_d7.hex_bb.Thm_DiamondRigidity_rooted_missing_below_must_be_middle
-- name    : DiamondRigidity.rooted_missing_below_must_be_middle
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T21:39:22.556782+00:00
-- url     : https://prove2.me/theorems/d7bba6c1-024f-53c7-b6da-f7b972e376cd
-- title:
--   Rooted missing below must be middle: **Rooted Middle-Placement Lemma:**
-- statement:
--   **Rooted Middle-Placement Lemma:**
--     If `bot ∈ F` is diamond-free and `x ∈ U \ F` lies strictly below some `d₀ ∈ F`,
--     then in any diamond `{a, b, c, d} ⊆ F ∪ {x}`, `x` must be a middle element.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `DiamondRigidity.rooted_missing_below_must_be_middle` from `src/lean/DiamondRigidityCore.lean` (`ARR-2026-0SWCQ5PNK09H5T6T`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Extremal Rigidity and a Dimensional Phase Transition for Diamond-Saturated Families in Boolean Lattices and Hypergrids", AIRR.SCIENCE record ARR-2026-0SWCQ5PNK09H5T6T, https://airr.science/papers/ARR-2026-0SWCQ5PNK09H5T6T/ (DOI: 10.5281/zenodo.24658510) — src/lean/DiamondRigidityCore.lean#L162-L199

import Definitions.hex_ef.hex_7e.Def_DiamondRigidityCore_9H5T6T

open DiamondRigidity DiamondRigidity.Poset

theorem DiamondRigidity.rooted_missing_below_must_be_middle {α : Type} (P : Poset α) {U F : α → Prop}
    {bot d₀ x a b c d : α}
    (hU : ∀ y, F y → U y) (hbot_min : ∀ y, U y → P.le bot y)
    (hbotF : F bot) (hd0F : F d₀) (hxd0 : P.lt x d₀)
    (hdf : DiamondFree P F)
    (ha : F a ∨ a = x) (hb : F b ∨ b = x) (hc : F c ∨ c = x) (hd : F d ∨ d = x)
    (hdiam : IsDiamond P a b c d) :
    (b = x ∧ F c ∧ F d) ∨ (c = x ∧ F b ∧ F d) := by sorry

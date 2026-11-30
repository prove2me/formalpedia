-- Prove2me | Theorems.hex_98.hex_78.Thm_PvsNP_subgroup_power_labels_injective
-- name    : PvsNP.subgroup_power_labels_injective
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T19:35:36.365948+00:00
-- url     : https://prove2.me/theorems/98783617-dfad-452b-931c-eaa4201afc3a
-- title:
--   Subgroup labels remain injective under separated powers
-- statement:
--   Let distinct labels belong to a subgroup of a group. If no strictly positive power of a base element below D lies in the subgroup, multiplying each label on the right by powers of the base with exponent below D gives distinct outputs for every label and exponent pair.
-- source:
--   Multiplicative coset labels for explicit Vandermonde probe features.

import Mathlib

theorem PvsNP.subgroup_power_labels_injective {G High : Type*} [Group G] {D : ℕ}
    (subgroup : Subgroup G) (base : G) (label : High → G)
    (inSubgroup : ∀ a, label a ∈ subgroup) (labelInjective : Function.Injective label)
    (separated : ∀ k, 0 < k → k < D → base ^ k ∉ subgroup) :
    Function.Injective (fun pair : High × Fin D => label pair.1 * base ^ pair.2.val) := by sorry

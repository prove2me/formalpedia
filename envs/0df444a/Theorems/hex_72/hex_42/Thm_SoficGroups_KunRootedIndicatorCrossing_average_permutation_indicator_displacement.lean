-- Prove2me | Theorems.hex_72.hex_42.Thm_SoficGroups_KunRootedIndicatorCrossing_average_permutation_indicator_displacement
-- name    : SoficGroups.KunRootedIndicatorCrossing.average_permutation_indicator_displacement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:25.142856+00:00
-- url     : https://prove2.me/theorems/7242a1b5-86f5-4bcb-abe7-11a05d819286
-- title:
--   SoficGroups.KunRootedIndicatorCrossing.average_permutation_indicator_displacement
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunRootedIndicatorCrossing
universe u
open Filter
open scoped BigOperators ComplexOrder InnerProductSpace Topology

theorem SoficGroups.KunRootedIndicatorCrossing.average_permutation_indicator_displacement
    {ι V : Type*} [Fintype ι] [Nonempty ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ) :
    (Fintype.card ι : ℂ)⁻¹ •
        (∑ i, (permutationUnitary (p i) (indicatorVector f) -
          indicatorVector f)) =
      permutationMarkov p (indicatorVector f) - indicatorVector f := by sorry

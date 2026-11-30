-- Prove2me | Theorems.hex_50.hex_8d.Thm_SoficGroups_KunRootedIndicatorCrossing_normalizedPairDisplacement_generator_of_model
-- name    : SoficGroups.KunRootedIndicatorCrossing.normalizedPairDisplacement_generator_of_model
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:25.142856+00:00
-- url     : https://prove2.me/theorems/508da46a-d52b-46a3-9335-c25d65191949
-- title:
--   SoficGroups.KunRootedIndicatorCrossing.normalizedPairDisplacement_generator_of_model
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

theorem SoficGroups.KunRootedIndicatorCrossing.normalizedPairDisplacement_generator_of_model
    {G ι V : Type*} [Group G] [Fintype ι] [Fintype V]
    (p : ι → Equiv.Perm V) (f : V → ℝ)
    (σ : G → Equiv.Perm V) (s : ι → G)
    (hone : σ 1 = 1) (hgenerator : ∀ i, σ (s i) = p i)
    (i : ι) :
    normalizedPairDisplacement p f σ (s i, 1) =
      normalizedIndicatorDisplacement p f (p i) := by sorry

-- Prove2me | Theorems.hex_b0.hex_f4.Thm_SoficGroups_KunFinitePermutationMarkovMass_sum_realPermutationMarkov
-- name    : SoficGroups.KunFinitePermutationMarkovMass.sum_realPermutationMarkov
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:26.206993+00:00
-- url     : https://prove2.me/theorems/b0f4d0bf-5495-4874-be07-36bb161630c1
-- title:
--   SoficGroups.KunFinitePermutationMarkovMass.sum_realPermutationMarkov
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunFinitePermutationMarkovMass
open scoped BigOperators

theorem SoficGroups.KunFinitePermutationMarkovMass.sum_realPermutationMarkov {V ι : Type*}
    [Fintype V] [Fintype ι] [Nonempty ι]
    (σ : ι → Equiv.Perm V) (f : V → ℝ) :
    (∑ x : V, realPermutationMarkov σ f x) = ∑ x : V, f x := by sorry

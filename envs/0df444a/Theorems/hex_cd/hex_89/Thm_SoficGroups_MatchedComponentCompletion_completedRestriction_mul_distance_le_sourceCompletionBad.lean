-- Prove2me | Theorems.hex_cd.hex_89.Thm_SoficGroups_MatchedComponentCompletion_completedRestriction_mul_distance_le_sourceCompletionBad
-- name    : SoficGroups.MatchedComponentCompletion.completedRestriction_mul_distance_le_sourceCompletionBad
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:27.241177+00:00
-- url     : https://prove2.me/theorems/cd890b15-f742-455a-a8d1-8be16d6685d5
-- title:
--   SoficGroups.MatchedComponentCompletion.completedRestriction_mul_distance_le_sourceCompletionBad
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.MatchedComponentCompletion
open scoped BigOperators

theorem SoficGroups.MatchedComponentCompletion.completedRestriction_mul_distance_le_sourceCompletionBad
    {V ι J : Type*} [Fintype V] [DecidableEq V]
    [Fintype ι] [Group J]
    (σ : ι → Equiv.Perm V) (p : J → Equiv.Perm V)
    (F : Finset J) (Z : Finset V)
    {j k : J} (hj : j ∈ F) (hk : k ∈ F) :
    SoficGroups.permutationDistance
      (completedRestriction (p (j * k)) Z)
      (completedRestriction (p j) Z * completedRestriction (p k) Z) ≤
        (sourceCompletionBad σ p F Z).card := by sorry

-- Prove2me | Theorems.hex_88.hex_54.Thm_PositivityTheory_KB_SimplicialChains_ph_chMap_left
-- name    : PositivityTheory.KB.SimplicialChains.ph_chMap_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:36:40.218157+00:00
-- url     : https://prove2.me/theorems/8854b6ee-c19f-50a5-9430-9b9d3ec1a42d
-- title:
--   Simplicial Chains: ph ch Map left
-- statement:
--   The Simplicial Chains construction uses the ph ch Map left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L212-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L212-L218

import Mathlib
import Definitions.hex_bf.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_RationalSuccAbove_RatSuccAboveSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SimplicialChains
variable {G : Type} [Group G]

theorem PositivityTheory.KB.SimplicialChains.ph_chMap_left (g : G) (n : ℕ) (c : HC G (n + 1)) :
    ph n (chMap (g * ·) (n + 1) c) = ph n c := by sorry

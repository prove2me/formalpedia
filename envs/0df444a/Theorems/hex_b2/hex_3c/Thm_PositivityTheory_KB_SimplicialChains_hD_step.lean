-- Prove2me | Theorems.hex_b2.hex_3c.Thm_PositivityTheory_KB_SimplicialChains_hD_step
-- name    : PositivityTheory.KB.SimplicialChains.hD_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:36:54.565308+00:00
-- url     : https://prove2.me/theorems/b23c594e-f34f-4762-a06d-b09b6bc083aa
-- title:
--   Simplicial Chains: h D step
-- statement:
--   The Simplicial Chains construction uses the h D step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L125-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L125-L133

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

theorem PositivityTheory.KB.SimplicialChains.hD_step (a : G) (n : ℕ)
    (h : ∀ c : HC G (n + 1), hbd G n (hD a n (hbd G n c)) = hbd G n c - rho a n (hbd G n c))
    (c : HC G (n + 1)) :
    hbd G (n + 1) (hD a (n + 1) c) + hD a n (hbd G n c) = c - rho a (n + 1) c := by sorry

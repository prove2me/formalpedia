-- Prove2me | Theorems.hex_69.hex_dd.Thm_PositivityTheory_KB_SimplicialChains_hbd_rho
-- name    : PositivityTheory.KB.SimplicialChains.hbd_rho
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:36:26.75188+00:00
-- url     : https://prove2.me/theorems/69dd65fd-605e-5d53-98ae-f4938189d8c2
-- title:
--   Simplicial Chains: hbd rho
-- statement:
--   The Simplicial Chains construction uses the hbd rho property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L122-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L122-L123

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

theorem PositivityTheory.KB.SimplicialChains.hbd_rho (a : G) (n : ℕ) (c : HC G (n + 1)) :
    hbd G n (rho a (n + 1) c) = rho a n (hbd G n c) := by sorry

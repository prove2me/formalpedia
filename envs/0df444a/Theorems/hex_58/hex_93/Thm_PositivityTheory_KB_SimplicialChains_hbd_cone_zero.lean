-- Prove2me | Theorems.hex_58.hex_93.Thm_PositivityTheory_KB_SimplicialChains_hbd_cone_zero
-- name    : PositivityTheory.KB.SimplicialChains.hbd_cone_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:36:32.640805+00:00
-- url     : https://prove2.me/theorems/5893b448-688f-5461-a8ef-edb75b47fa3e
-- title:
--   Simplicial Chains: hbd cone zero
-- statement:
--   The Simplicial Chains construction uses the hbd cone zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L58-L62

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
variable {X Y Z : Type}

theorem PositivityTheory.KB.SimplicialChains.hbd_cone_zero (a : X) (c : HC X 0) : hbd X 0 (cone a 0 c) = c := by sorry

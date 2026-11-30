-- Prove2me | Theorems.hex_6a.hex_71.Thm_PositivityTheory_KB_SimplicialChains_hbd_cone_succ
-- name    : PositivityTheory.KB.SimplicialChains.hbd_cone_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:20:00.429646+00:00
-- url     : https://prove2.me/theorems/6a714acb-1e9e-4278-b1dd-a1208f066916
-- title:
--   Simplicial Chains: hbd cone succ
-- statement:
--   The Simplicial Chains construction uses the hbd cone succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L64-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L64-L80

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

theorem PositivityTheory.KB.SimplicialChains.hbd_cone_succ (a : X) (n : ℕ) (c : HC X (n + 1)) :
    hbd X (n + 1) (cone a (n + 1) c) = c - cone a n (hbd X n c) := by sorry

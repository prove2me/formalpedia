-- Prove2me | Theorems.hex_bb.hex_4c.Thm_PositivityTheory_KB_SimplicialChains_hbd_chMap
-- name    : PositivityTheory.KB.SimplicialChains.hbd_chMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:19:42.681078+00:00
-- url     : https://prove2.me/theorems/bb4cb9b2-8fb1-59b1-8477-34aea47207a7
-- title:
--   Simplicial Chains: hbd ch Map
-- statement:
--   The Simplicial Chains construction uses the hbd ch Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/RationalSuccAbove/RatSuccAboveSucc.lean#L41-L45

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

theorem PositivityTheory.KB.SimplicialChains.hbd_chMap (f : X → Y) (n : ℕ) (c : HC X (n + 1)) :
    hbd Y n (chMap f (n + 1) c) = chMap f n (hbd X n c) := by sorry

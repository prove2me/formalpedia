-- Prove2me | Theorems.hex_a8.hex_60.Thm_GlobalTheory_Branching_RankTwo_small_act
-- name    : GlobalTheory.Branching.RankTwo.small_act
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T07:16:57.392294+00:00
-- url     : https://prove2.me/theorems/a860e6af-c5a3-5f7b-91f8-a6caa404c304
-- title:
--   Rank Two: small act
-- statement:
--   The Rank Two construction uses the small act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L69-L73

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BranchingRankTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
noncomputable section
open GlobalTheory GlobalTheory.Branching GlobalTheory.Branching.RankTwo

theorem GlobalTheory.Branching.RankTwo.small_act (mu : DomWeight 1) (g : GL (Fin 1) ℂ) (f : nablaSq ℂ 1 mu) :
    sqRep ℂ 1 mu g f = (g 0 0) ^ mu.w 0 • f := by sorry

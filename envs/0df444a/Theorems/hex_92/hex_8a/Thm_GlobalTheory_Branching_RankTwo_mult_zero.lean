-- Prove2me | Theorems.hex_92.hex_8a.Thm_GlobalTheory_Branching_RankTwo_mult_zero
-- name    : GlobalTheory.Branching.RankTwo.mult_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:23:07.970749+00:00
-- url     : https://prove2.me/theorems/928ae4b3-b244-4645-a943-ebc9263584fd
-- title:
--   Rank Two: mult zero
-- statement:
--   The Rank Two construction uses the mult zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L150-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L150-L162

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
variable {H : Type} [Group H] {ι : H →* GL (Fin 1) ℂ}

theorem GlobalTheory.Branching.RankTwo.mult_zero (hs : Separates ι) (lam : DomWeight 2) (mu : DomWeight 1) (hn : ¬ Interlace h12 lam mu) :
    mult ι h12 lam mu = 0 := by sorry

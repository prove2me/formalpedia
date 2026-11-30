-- Prove2me | Theorems.hex_7f.hex_da.Thm_GlobalTheory_Branching_RankTwo_mult_clause
-- name    : GlobalTheory.Branching.RankTwo.mult_clause
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:33:51.922189+00:00
-- url     : https://prove2.me/theorems/7fdab9ae-62e0-55f5-8368-89db59580f35
-- title:
--   Rank Two: mult clause
-- statement:
--   The Rank Two construction uses the mult clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L259-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L259-L265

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

theorem GlobalTheory.Branching.RankTwo.mult_clause (lam : DomWeight 2) (mu : DomWeight 1) :
    ((Interlace h12 lam mu → mult (MonoidHom.id _) h12 lam mu = 1) ∧
      (¬ Interlace h12 lam mu → mult (MonoidHom.id _) h12 lam mu = 0)) ∧
    ((Interlace h12 lam mu → mult (unitaryIncl 1) h12 lam mu = 1) ∧
      (¬ Interlace h12 lam mu → mult (unitaryIncl 1) h12 lam mu = 0)) := by sorry

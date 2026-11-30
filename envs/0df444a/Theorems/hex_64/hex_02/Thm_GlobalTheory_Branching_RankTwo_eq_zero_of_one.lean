-- Prove2me | Theorems.hex_64.hex_02.Thm_GlobalTheory_Branching_RankTwo_eq_zero_of_one
-- name    : GlobalTheory.Branching.RankTwo.eq_zero_of_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:33:53.536429+00:00
-- url     : https://prove2.me/theorems/64028210-ba50-56e3-bcab-04d576939018
-- title:
--   Rank Two: eq zero of one
-- statement:
--   The Rank Two construction uses the eq zero of one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L139-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L139-L144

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

theorem GlobalTheory.Branching.RankTwo.eq_zero_of_one (lam : DomWeight 2) (mu : DomWeight 1)
    (T : (smallRep ι mu).IntertwiningMap (resRep ι h12 lam)) (h : T (one' mu) = 0) : T = 0 := by sorry

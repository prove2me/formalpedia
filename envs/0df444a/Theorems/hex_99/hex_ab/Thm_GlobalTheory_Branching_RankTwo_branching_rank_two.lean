-- Prove2me | Theorems.hex_99.hex_ab.Thm_GlobalTheory_Branching_RankTwo_branching_rank_two
-- name    : GlobalTheory.Branching.RankTwo.branching_rank_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:19:46.765355+00:00
-- url     : https://prove2.me/theorems/99ab42d8-1d44-5c26-bb0e-56c5c34e4efc
-- title:
--   Rank Two: branching rank two
-- statement:
--   The Rank Two construction uses the branching rank two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L367-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L367-L369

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

theorem GlobalTheory.Branching.RankTwo.branching_rank_two (lam : DomWeight 2) :
    BranchesAlong (MonoidHom.id (GL (Fin 1) ℂ)) h12 lam ∧ BranchesAlong (unitaryIncl 1) h12 lam := by sorry

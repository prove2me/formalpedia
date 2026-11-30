-- Prove2me | Theorems.hex_63.hex_49.Thm_GlobalTheory_Branching_RankTwo_comps_apply
-- name    : GlobalTheory.Branching.RankTwo.comps_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:18:37.587744+00:00
-- url     : https://prove2.me/theorems/63495bfd-e12c-596e-ad0d-7b8b05550cdb
-- title:
--   Rank Two: comps apply
-- statement:
--   The Rank Two construction uses the comps apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L292-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L292-L299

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

theorem GlobalTheory.Branching.RankTwo.comps_apply (lam : DomWeight 2) [Fintype (Below h12 lam)] [DecidableEq (Below h12 lam)]
    (f : nablaSq ℂ 2 lam) (mu : Below h12 lam) : comps lam f mu = coeff (expo lam mu.1) f.1 • one' mu.1 := by sorry

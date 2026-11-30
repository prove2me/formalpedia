-- Prove2me | Theorems.hex_99.hex_ce.Thm_GlobalTheory_Branching_RankTwo_coeff_res
-- name    : GlobalTheory.Branching.RankTwo.coeff_res
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T10:17:39.603425+00:00
-- url     : https://prove2.me/theorems/99cefd19-b5f1-442a-97d7-0a4b8c49fc29
-- title:
--   Rank Two: coeff res
-- statement:
--   The Rank Two construction uses the coeff res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L30-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L30-L51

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

theorem GlobalTheory.Branching.RankTwo.coeff_res (lam : DomWeight 2) (g : GL (Fin 1) ℂ) (f : MvPolynomial (Fin 2 × Fin 2) ℂ) (m : Fin 2 × Fin 2 →₀ ℕ) :
    coeff m (sqAct ℂ 2 lam (embGL ℂ 1 2 h12 g) f) =
      (g 0 0) ^ (lam.w 1 + (m (0, 0) + m (0, 1) : ℕ)) * coeff m f := by sorry

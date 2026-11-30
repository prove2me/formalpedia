-- Prove2me | Theorems.hex_8c.hex_78.Thm_GlobalTheory_Branching_RankTwo_big_supp
-- name    : GlobalTheory.Branching.RankTwo.big_supp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:09:35.809681+00:00
-- url     : https://prove2.me/theorems/8c78f73d-3fe2-43cc-b185-aaf140bc6d97
-- title:
--   Rank Two: big supp
-- statement:
--   The Rank Two construction uses the big supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L75-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/BranchingRankTwo.lean#L75-L85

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

theorem GlobalTheory.Branching.RankTwo.big_supp (lam : DomWeight 2) (f : nablaSq ℂ 2 lam) (m : Fin 2 × Fin 2 →₀ ℕ) (hm : coeff m f.1 ≠ 0) :
    ((m (0, 0) + m (1, 0) : ℕ) : ℤ) = lam.w 0 - lam.w 1 ∧ m (0, 1) = 0 ∧ m (1, 1) = 0 := by sorry

-- Prove2me | Theorems.hex_be.hex_43.Thm_Formalism_MainNotions_UnusedSlot33_BernoulliSums_sum_bern_card
-- name    : Formalism.MainNotions.UnusedSlot33.BernoulliSums.sum_bern_card
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:02:19.627414+00:00
-- url     : https://prove2.me/theorems/be43810f-498a-513f-9568-8f002b4dec65
-- title:
--   Bernoulli Sums: sum bern card
-- statement:
--   The Bernoulli Sums construction uses the sum bern card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/BranchingInterlacingPairs.lean#L18-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/BranchingInterlacingPairs.lean#L18-L29

import Mathlib
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b5.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_BranchingInterlacingPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Finset
open Formalism.MainNotions.UnusedSlot33.BernoulliSums
variable {α : Type*} [Fintype α]

theorem Formalism.MainNotions.UnusedSlot33.BernoulliSums.sum_bern_card (δ : ℝ) (f : ℕ → ℝ) :
    ∑ T : Finset α, bern δ T * f T.card =
      ∑ ν ∈ range (Fintype.card α + 1),
        (bernsteinPolynomial ℝ (Fintype.card α) ν).eval δ * f ν := by sorry

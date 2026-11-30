-- Prove2me | Theorems.hex_5b.hex_91.Thm_Formalism_MainNotions_UnusedSlot33_BernoulliSums_sum_bern_var
-- name    : Formalism.MainNotions.UnusedSlot33.BernoulliSums.sum_bern_var
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:05:39.322791+00:00
-- url     : https://prove2.me/theorems/5b916fed-b8b7-5303-a231-e8c19d38c8b7
-- title:
--   Bernoulli Sums: sum bern var
-- statement:
--   The Bernoulli Sums construction uses the sum bern var property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/BranchingInterlacingPairs.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/BranchingInterlacingPairs.lean#L36-L46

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

theorem Formalism.MainNotions.UnusedSlot33.BernoulliSums.sum_bern_var (δ : ℝ) :
    ∑ T : Finset α, bern δ T * (((Fintype.card α : ℕ) : ℝ) * δ - T.card) ^ 2 =
      (Fintype.card α : ℝ) * δ * (1 - δ) := by sorry

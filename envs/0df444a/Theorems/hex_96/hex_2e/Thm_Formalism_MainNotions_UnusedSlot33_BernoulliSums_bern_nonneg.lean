-- Prove2me | Theorems.hex_96.hex_2e.Thm_Formalism_MainNotions_UnusedSlot33_BernoulliSums_bern_nonneg
-- name    : Formalism.MainNotions.UnusedSlot33.BernoulliSums.bern_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:50:47.983879+00:00
-- url     : https://prove2.me/theorems/962e33d4-a4b4-5c30-9dd6-21200fd8ea72
-- title:
--   Bernoulli Sums: bern nonneg
-- statement:
--   The Bernoulli Sums construction uses the bern nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/BranchingInterlacingPairs.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/BranchingInterlacingPairs.lean#L14-L16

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

theorem Formalism.MainNotions.UnusedSlot33.BernoulliSums.bern_nonneg {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (T : Finset α) : 0 ≤ bern δ T := by sorry

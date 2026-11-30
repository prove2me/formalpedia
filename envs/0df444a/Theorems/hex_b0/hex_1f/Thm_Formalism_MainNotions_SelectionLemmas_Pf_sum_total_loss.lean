-- Prove2me | Theorems.hex_b0.hex_1f.Thm_Formalism_MainNotions_SelectionLemmas_Pf_sum_total_loss
-- name    : Formalism.MainNotions.SelectionLemmas.Pf.sum_total_loss
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:46:31.442214+00:00
-- url     : https://prove2.me/theorems/b01f7060-b508-5514-b5e3-b14736e41bc0
-- title:
--   Pf: sum total loss
-- statement:
--   The Pf construction uses the sum total loss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumTotalLoss.lean#L11-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/SegmentDegree/SumTotalLoss.lean#L11-L54

import Definitions.hex_48.hex_34.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumMemLaSet
import Definitions.hex_78.hex_13.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_SumTotalLoss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Finset Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas

theorem Formalism.MainNotions.SelectionLemmas.Pf.sum_total_loss (r J N : ℕ) (k Y A : ℝ) (hr : 2 ≤ r) (hk : 5 ≤ k) (hY : 1 ≤ Y) (hJN : J ≤ N) (hN : 1 ≤ N)
    (hA : 1 - 1 / (32 * Y) ≤ A) (hA1 : A ≤ 1) (hlt : 0 < 1 - 1 * (N : ℝ) * (r : ℝ) ^ 2 * k / Y) :
    0 ≤ 1 - 5 / Y ∧ 0 ≤ 1 - 1 / Y ∧ 0 ≤ 1 - (r : ℝ) / (2 * Y) ∧ 1 - 5 / Y ≤ 1 ∧ 1 - 1 / Y ≤ 1 ∧
      1 - (r : ℝ) / (2 * Y) ≤ 1 ∧
      1 - 1 * (N : ℝ) * (r : ℝ) ^ 2 * k / Y ≤ A ^ J * sumEta r Y ^ N := by sorry

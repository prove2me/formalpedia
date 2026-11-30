-- Prove2me | Theorems.hex_b4.hex_27.Thm_Formalism_MainNotions_flipOneThree_Pf_sum_pi_option_split
-- name    : Formalism.MainNotions.flipOneThree.Pf.sum_pi_option_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:03:27.138712+00:00
-- url     : https://prove2.me/theorems/b4272a21-4b15-58b4-9406-af81c40da6d5
-- title:
--   Pf: sum pi option split
-- statement:
--   The Pf construction uses the sum pi option split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LocalHypothesisOfGlobal.lean#L74-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/LocalHypothesisOfGlobal.lean#L74-L95

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_a9.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LocalHypothesisOfGlobal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree

theorem Formalism.MainNotions.flipOneThree.Pf.sum_pi_option_split {α : Type} [Fintype α] [DecidableEq α] (S : Finset ℕ) (h : (α → ℕ) → ℕ → ℝ) :
    ∑ A' ∈ Fintype.piFinset (fun _ : Option α => S), h (fun i => A' (some i)) (A' none) =
      ∑ f ∈ Fintype.piFinset (fun _ : α => S), ∑ x ∈ S, h f x := by sorry

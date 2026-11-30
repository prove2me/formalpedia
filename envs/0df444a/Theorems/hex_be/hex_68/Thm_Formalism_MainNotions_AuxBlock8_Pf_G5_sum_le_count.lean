-- Prove2me | Theorems.hex_be.hex_68.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_sum_le_count
-- name    : Formalism.MainNotions.AuxBlock8.Pf.G5.sum_le_count
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:50:59.311266+00:00
-- url     : https://prove2.me/theorems/be68bd30-bd72-497a-aeac-6d58c4eee549
-- title:
--   G5: sum le count
-- statement:
--   The G5 construction uses the sum le count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/ThirdEstimateOfNumericFacts.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/ThirdEstimateOfNumericFacts.lean#L33-L42

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_13.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_ThirdEstimateOfNumericFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.AuxBlock8.Pf.G5.sum_le_count (S : Finset ℕ) (y c : ℝ) (hy : 0 ≤ y) (hc : 0 ≤ c) (f : ℕ → ℝ)
    (hS : ∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ y) (hf : ∀ p ∈ S, f p ≤ c) : ∑ p ∈ S, f p ≤ c * (y + 2) := by sorry

-- Prove2me | Theorems.hex_80.hex_f2.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_prime_sum_facts_of_scaled
-- name    : Formalism.MainNotions.AuxBlock8.Pf.G5.prime_sum_facts_of_scaled
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T18:45:43.440362+00:00
-- url     : https://prove2.me/theorems/80f2dd92-ae59-56d0-8005-41d889c5b6a8
-- title:
--   G5: prime sum facts of scaled
-- statement:
--   The G5 construction uses the prime sum facts of scaled property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeSumNumericFacts.lean#L375-L406
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/PrimeSumNumericFacts.lean#L375-L406

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_7a.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NinthBoundArithB
import Definitions.hex_e6.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSumNumericFacts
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

theorem Formalism.MainNotions.AuxBlock8.Pf.G5.prime_sum_facts_of_scaled {D : D7} {L : SizeData₂ D} {K : Consts} {C bo : ℝ} (hC : 0 ≤ C) (N : Nu.NumG5' D L K (40 * C) bo) :
    PrimeSumNumericFacts D L K C bo := by sorry

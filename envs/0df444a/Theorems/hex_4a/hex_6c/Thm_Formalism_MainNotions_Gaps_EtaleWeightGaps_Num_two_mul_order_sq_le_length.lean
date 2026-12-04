-- Prove2me | Theorems.hex_4a.hex_6c.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_two_mul_order_sq_le_length
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.two_mul_order_sq_le_length
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T16:45:52.641061+00:00
-- url     : https://prove2.me/theorems/4a6c0130-a2ba-5cba-85f9-ebd04de23a22
-- title:
--   Num: two mul order sq le length
-- statement:
--   The Num construction uses the two mul order sq le length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/FourthHypothesisOfParams.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/FourthHypothesisOfParams.lean#L18-L24

import Definitions.hex_62.hex_57.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_NonvanishingSectionCondition
import Definitions.hex_2c.hex_eb.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PolyConstantLeZBasePowFour
import Definitions.hex_1b.hex_37.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FourthHypothesisOfParams
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.MainNotions.Gaps.EtaleWeightGaps.Num
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}
variable (T : ParamsT D L P) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Num.two_mul_order_sq_le_length : 2 * (T.TO : ℝ) ^ 2 ≤ ((runOf T S hZ).kl : ℝ) := by sorry

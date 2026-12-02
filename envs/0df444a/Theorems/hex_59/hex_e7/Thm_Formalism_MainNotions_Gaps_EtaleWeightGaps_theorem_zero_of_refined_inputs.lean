-- Prove2me | Theorems.hex_59.hex_e7.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_theorem_zero_of_refined_inputs
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.theorem_zero_of_refined_inputs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:58:04.789378+00:00
-- url     : https://prove2.me/theorems/59e756d7-960b-59ed-9ac2-1c942963f18b
-- title:
--   Etale Weight Gaps: theorem zero of refined inputs
-- statement:
--   The Etale Weight Gaps construction uses the theorem zero of refined inputs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/TheoremZeroOfRefinedInputs.lean#L8-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/TheoremZeroOfRefinedInputs.lean#L8-L31

import Definitions.hex_e2.hex_a1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroBundledOfLift
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_20.hex_df.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfRefinedInputs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.theorem_zero_of_refined_inputs {D : D7} {B : Formalism.MainNotions.WeightFamilies.Prov D} {P : Formalism.MainNotions.ModuliIntegralCharts.Prov D} : Conclusion1OfComb4 (D := D) (B := B) (P := P) := by sorry

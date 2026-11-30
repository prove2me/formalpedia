-- Prove2me | Theorems.hex_66.hex_11.Thm_Formalism_MainNotions_StandardLattice_integrality_of_commutation
-- name    : Formalism.MainNotions.StandardLattice.integrality_of_commutation
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:31:34.892203+00:00
-- url     : https://prove2.me/theorems/66110d79-ae47-54d7-b177-2a4126947102
-- title:
--   Standard Lattice: integrality of commutation
-- statement:
--   The Standard Lattice construction uses the integrality of commutation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/IntegralityOfCommutation.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/IntegralityOfCommutation.lean#L7-L9

import Definitions.hex_93.hex_39.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_NonvanishingBesselPeriod
import Definitions.hex_c0.hex_e3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiscreteSeriesWeylDimension
import Definitions.hex_b7.hex_4d.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SfromGLe
import Definitions.hex_0a.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IntegralityOfCommutation
import Theorems.hex_35.hex_c1.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_integrality_of_commutation
import Theorems.hex_04.hex_56.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_integrality_of_commutation
import Theorems.hex_82.hex_75.Thm_Formalism_MainNotions_JointEigenvalueBoundsFromAnyDatum_integrality_of_commutation
import Theorems.hex_2c.hex_f5.Thm_Formalism_MainNotions_NonGenericAndKTwoTheorems_integrality_of_commutation
import Theorems.hex_a4.hex_6d.Thm_Formalism_MainNotions_OnePlaceEstimates_integrality_of_commutation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLattice

theorem Formalism.MainNotions.StandardLattice.integrality_of_commutation (D : Formalism.BasicNotions.D7) (hF : Formalism.MainNotions.PlaceDegreeData.DiscreteSeriesLowestKTypeFormula D) (hW : Formalism.MainNotions.DiscreteSeriesWeylDimension.WeylForK)
    (hM : Formalism.MainNotions.DiscreteSeriesWeylDimension.LowKMultOne) : Adm3 D := by sorry

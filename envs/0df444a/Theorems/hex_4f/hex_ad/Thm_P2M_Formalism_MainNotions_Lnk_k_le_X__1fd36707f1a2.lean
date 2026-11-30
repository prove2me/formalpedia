-- Prove2me | Theorems.hex_4f.hex_ad.Thm_P2M_Formalism_MainNotions_Lnk_k_le_X__1fd36707f1a2
-- name    : P2M_Formalism_MainNotions_Lnk_k_le_X__1fd36707f1a2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:03:07.075404+00:00
-- url     : https://prove2.me/theorems/4fad3b63-92ac-5a8d-a7d1-faf8157a0b79
-- title:
--   P2 M Formalism Main Notions Lnk k le X  1fd36707f1a2: P2 M Formalism Main Notions Lnk k le X  1fd36707f1a2
-- statement:
--   The P2 M Formalism Main Notions Lnk k le X  1fd36707f1a2 construction uses the P2 M Formalism Main Notions Lnk k le X  1fd36707f1a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L1508-L1512
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L1508-L1512

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_7d.hex_4e.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_JointDModelAppliesUnitLattice
import Definitions.hex_e4.hex_41.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_SubThreeMulLogTwoLe
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_bb.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_QuadraticLogDerivCongr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData
variable {D : D7} {L : SizeData₂ D}

theorem P2M_Formalism_MainNotions_Lnk_k_le_X__1fd36707f1a2 (sK : SizeK L) (hE1 : L.sc.x ^ (5 : ℝ) ≤ Real.exp (1 * L.sc.x ^ (L.sc.eps / 3))) :
    (D.R.k : ℝ) ≤ L.sc.X' := by sorry

alias «Formalism».«MainNotions».«Lnk».«k_le_X'» := P2M_Formalism_MainNotions_Lnk_k_le_X__1fd36707f1a2

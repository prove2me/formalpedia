-- Prove2me | Theorems.hex_99.hex_d7.Thm_P2M_Formalism_MainNotions_Lnk_Mod_card_TT__d3aee8f92a61
-- name    : P2M_Formalism_MainNotions_Lnk_Mod_card_TT__d3aee8f92a61
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:03:03.43689+00:00
-- url     : https://prove2.me/theorems/99d73cf4-253c-5ac6-ab50-06132ec1212d
-- title:
--   P2 M Formalism Main Notions Lnk Mod card TT  d3aee8f92a61: P2 M Formalism Main Notions Lnk Mod card TT  d3aee8f92a61
-- statement:
--   The P2 M Formalism Main Notions Lnk Mod card TT  d3aee8f92a61 construction uses the P2 M Formalism Main Notions Lnk Mod card TT  d3aee8f92a61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L446-L447
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/QuadraticLogDerivCongr.lean#L446-L447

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
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ} {Fm : FamP eps} {x : ℝ}
open Formalism.MainNotions.Lnk.Mod
variable (M : Mod Fm x)

theorem P2M_Formalism_MainNotions_Lnk_Mod_card_TT__d3aee8f92a61 : M.TT.card = Fintype.card ↥(Fm.TTn x) := by sorry

alias «Formalism».«MainNotions».«Lnk».«Mod».«card_TT'» := P2M_Formalism_MainNotions_Lnk_Mod_card_TT__d3aee8f92a61

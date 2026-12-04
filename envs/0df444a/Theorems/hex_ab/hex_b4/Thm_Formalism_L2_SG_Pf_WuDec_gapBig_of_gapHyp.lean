-- Prove2me | Theorems.hex_ab.hex_b4.Thm_Formalism_L2_SG_Pf_WuDec_gapBig_of_gapHyp
-- name    : Formalism.L2.SG.Pf.WuDec.gapBig_of_gapHyp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:29:51.518504+00:00
-- url     : https://prove2.me/theorems/abb4650d-e7d2-5904-96b7-f3b730dd24dd
-- title:
--   Wu Dec: gap Big of gap Hyp
-- statement:
--   The Wu Dec construction uses the gap Big of gap Hyp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WuDecayAll.lean#L44-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/WuDecayAll.lean#L44-L75

import Mathlib
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_b7.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WuDecayPf
import Definitions.hex_67.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SettingBlocks
import Definitions.hex_93.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_GgExistsAddCharNeOne
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
import Definitions.hex_9e.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_TensInt
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_cc.hex_64.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_LocWSOf
import Definitions.hex_3c.hex_6c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_QuotRaw
import Definitions.hex_c0.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LintegralFinProd
import Definitions.hex_ea.hex_21.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WuDecayAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.WuDecay
open scoped InnerProductSpace ENNReal NNReal
open Matrix
set_option linter.unusedVariables false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WuDec
open Formalism.L2.SG.SplitPrimeNormLemmas Formalism.L2.SG.WuDecayPf

theorem Formalism.L2.SG.Pf.WuDec.gapBig_of_gapHyp (D : D7) (hG : Formalism.L2.SG.ConcreteSettingExists.GapHyp D) (τ : D.what₂.Tau) :
    Formalism.MainNotions.CayleySignature.GapBig D.R.k D.R.rS (Formalism.MainNotions.b48 D τ) := by sorry

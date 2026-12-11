-- Prove2me | Theorems.hex_61.hex_db.Thm_GlobalTheory_SeeSawLastValue_contAut_biLift
-- name    : GlobalTheory.SeeSawLastValue.contAut_biLift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T16:44:28.981819+00:00
-- url     : https://prove2.me/theorems/61db28ad-b5fa-5dfe-b6ea-cac66a72c631
-- title:
--   See Saw Last Value: cont Aut bi Lift
-- statement:
--   The See Saw Last Value construction uses the cont Aut bi Lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawLastTwoStepsDoubleLiftPeriodValue.lean#L124-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SeeSawLastTwoStepsDoubleLiftPeriodValue.lean#L124-L158

import Mathlib
import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousIntegralCompactAutomorphicQuotientPara
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HandBFSmul
import Definitions.hex_ed.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiThetaOfVac
import Definitions.hex_9e.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselPeriodLinearAndTranslationCombination
import Definitions.hex_17.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFlatMapIndepUnfoldingStep
import Definitions.hex_f3.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationDisjointPlacesCommuteVacua
import Definitions.hex_1a.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawCommonRealDatumBiThetaVacuumContractionStatement
import Definitions.hex_16.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawUnfoldedDataEqKernelDataAtLevel
import Definitions.hex_d6.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastTwoStepsDoubleLiftPeriodEqIntegralStatement
import Definitions.hex_60.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawLastTwoStepsDoubleLiftPeriodValue
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SeeSawLastValue
variable {D : D7}

theorem GlobalTheory.SeeSawLastValue.contAut_biLift (hB : BiAct D) {ψ : AddChar (AF D.host.F) ℂ} {A S A' : HSp D} {χA χS χS' χA' : (AE D)ˣ →* Circle}
    {oma : Om A S} {omb : Om S A'} (ha : IsWeilDatumO ψ A S χA χS oma) (hb : IsWeilDatumO ψ S A' χS' χA' omb)
    (cA : CoCpt A) (cS : CoCpt S) (vA : Vol A) (vS : Vol S) {φ : GA D A → ℂ} (hφ : IsContAut A φ)
    {C : WO A S → WO S A' → ℂ} (hC : IsBiTheta ψ A S A' C) : IsContAut A' (biLift oma omb vA vS φ C) := by sorry

-- Prove2me | Theorems.hex_7e.hex_1e.Thm_GlobalTheory_LevRingDesc_pull_smul
-- name    : GlobalTheory.LevRingDesc.pull_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:48:52.576479+00:00
-- url     : https://prove2.me/theorems/7e1e40de-be28-5150-90cb-29bb88dc4102
-- title:
--   Lev Ring Desc: pull smul
-- statement:
--   The Lev Ring Desc construction uses the pull smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCoverCuspFormPullbackInjectiveDescent.lean#L38-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelCoverCuspFormPullbackInjectiveDescent.lean#L38-L43

import Mathlib
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_77.hex_69.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentRulBC
import Definitions.hex_d6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackExistsUnique
import Definitions.hex_90.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NvalNonnegIff
import Definitions.hex_80.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormIffLevelCoverPullbackStatement
import Definitions.hex_0e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeterssonLevelCoverPullbackProbabilityStatement
import Definitions.hex_8b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionConstantOnFibresDescendsStatement
import Definitions.hex_7d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsCoefficientFieldChange
import Definitions.hex_8b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralRuleRuleBaseChangeCoeffFieldIff
import Definitions.hex_ee.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntValuationPrimeBack
import Definitions.hex_fe.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisStableLatticeRationalSpanInclusionsStatement
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_d8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelCoverCuspFormPullbackInjectiveDescent
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a5.hex_3c.Thm_GlobalTheory_AbLaw_SecOnR_pull_smul
import Theorems.hex_1d.hex_ac.Thm_GlobalTheory_LevPullModel_pull_smul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.LevRingDesc
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l}

theorem GlobalTheory.LevRingDesc.pull_smul {d : DeltaDat Xo c 0} {f : Rul Xo c} {g : Rul d.Xo₂ d.c₂} (t : c.F) (h : Pull d f g) :
    Pull d (t • f) ((d.eF t : d.c₂.F) • g) := by sorry

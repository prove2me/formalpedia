-- Prove2me | Theorems.hex_64.hex_f7.Thm_GlobalTheory_Published_CharCrysModel_of_hypotheses_m_alt_alt
-- name    : GlobalTheory.Published.CharCrysModel.of_hypotheses_m_alt_alt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:08:02.178167+00:00
-- url     : https://prove2.me/theorems/64f7ba90-e2e1-5cf7-b33e-f205d6553834
-- title:
--   Char Crys Model: of hypotheses m alt alt
-- statement:
--   The Char Crys Model construction uses the of hypotheses m alt alt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/ModularityOfHyps.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ThresholdArguments/DenseThresholdCases/ModularityOfHyps.lean#L13-L14

import Definitions.hex_bf.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_DiscreteSeriesCoefficientsCuspidal
import Definitions.hex_71.hex_33.Def_Development_AutomorphicArithmetic_Foundations_UnitarySphericalFixing_SatakeParameters_PotentialCrystallinity_ModularityOfHyps
import Definitions.hex_d6.hex_dd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ThresholdArguments_DenseThresholdCases_ModularityOfHyps
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.LocLanglands GlobalTheory.WeilDeligne GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LocGL
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.CharCrysModel

theorem GlobalTheory.Published.CharCrysModel.of_hypotheses_m_alt_alt (hD : HeckeLAdicCharacterDeRham) (hB : DeRhamPotSemistable) (hW : AlgebraicCharacterWD)
 : HeckeLAdicCharacterCrystalline := by sorry

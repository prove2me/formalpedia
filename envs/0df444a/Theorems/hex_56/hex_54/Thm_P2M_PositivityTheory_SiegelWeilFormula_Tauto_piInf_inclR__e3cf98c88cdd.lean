-- Prove2me | Theorems.hex_56.hex_54.Thm_P2M_PositivityTheory_SiegelWeilFormula_Tauto_piInf_inclR__e3cf98c88cdd
-- name    : P2M_PositivityTheory_SiegelWeilFormula_Tauto_piInf_inclR__e3cf98c88cdd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:32:08.421051+00:00
-- url     : https://prove2.me/theorems/565470d3-7a50-51bd-8220-3654c58faaa6
-- title:
--   P2 M Positivity Theory Siegel Weil Formula Tauto pi Inf incl R  e3cf98c88cdd: P2 M Positivity Theory Siegel Weil Formula Tauto pi Inf incl R  e3cf98c88cdd
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula Tauto pi Inf incl R  e3cf98c88cdd construction uses the P2 M Positivity Theory Siegel Weil Formula Tauto pi Inf incl R  e3cf98c88cdd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaAutomorphy/PiInfInclR.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ThetaAutomorphy/PiInfInclR.lean#L26-L28

import Definitions.hex_7d.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AuxiliaryPrimeFunction
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_90.hex_dd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_CompFinFinOne
import Definitions.hex_9d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAdelicThetaSumSqParsevalSecondVariable
import Definitions.hex_78.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLines
import Definitions.hex_15.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaAutomorphy_PiInfInclR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Tauto
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.kfour PositivityTheory.SiegelWeilFormula.Place

theorem P2M_PositivityTheory_SiegelWeilFormula_Tauto_piInf_inclR__e3cf98c88cdd {w : InfinitePlace F} (τ : EmbOver E w) (e : E) : piInf τ (inclR (F := F) (AF F) e) = τ.1 e := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«Tauto».«piInf_inclR'» := P2M_PositivityTheory_SiegelWeilFormula_Tauto_piInf_inclR__e3cf98c88cdd

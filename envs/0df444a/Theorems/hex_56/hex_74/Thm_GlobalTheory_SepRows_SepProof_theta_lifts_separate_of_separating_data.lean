-- Prove2me | Theorems.hex_56.hex_74.Thm_GlobalTheory_SepRows_SepProof_theta_lifts_separate_of_separating_data
-- name    : GlobalTheory.SepRows.SepProof.theta_lifts_separate_of_separating_data
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-19T00:41:59.138045+00:00
-- url     : https://prove2.me/theorems/56747c00-5dbf-5b97-a561-5de41287159b
-- title:
--   Sep Proof: theta lifts separate of separating data
-- statement:
--   The Sep Proof construction uses the theta lifts separate of separating data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ThetaLiftsSeparateOfSeparatingData.lean#L20-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ThetaLiftsSeparateOfSeparatingData.lean#L20-L131

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_81.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopSeparation
import Definitions.hex_cb.hex_fc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_BernsteinUnitaryProductIrreducible
import Definitions.hex_23.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopSeparationStatement
import Definitions.hex_3b.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ThetaLiftsSeparateOfSeparatingData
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.SepRows
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Mi.SepPer (contLeft)
noncomputable section
open GlobalTheory GlobalTheory.SepRows GlobalTheory.SepRows.SepProof
set_option maxHeartbeats 1000000
open Classical

theorem GlobalTheory.SepRows.SepProof.theta_lifts_separate_of_separating_data : _root_.GlobalTheory.FunPr.ThetaLocalInputs → TopSep := by sorry

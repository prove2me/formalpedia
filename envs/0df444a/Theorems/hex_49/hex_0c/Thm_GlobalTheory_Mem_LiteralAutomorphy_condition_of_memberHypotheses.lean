-- Prove2me | Theorems.hex_49.hex_0c.Thm_GlobalTheory_Mem_LiteralAutomorphy_condition_of_memberHypotheses
-- name    : GlobalTheory.Mem.LiteralAutomorphy.condition_of_memberHypotheses
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T09:33:06.378647+00:00
-- url     : https://prove2.me/theorems/490ce3e1-dc1f-59d3-a7a5-4ffffb369a9b
-- title:
--   Literal Automorphy: condition of member Hypotheses
-- statement:
--   The Literal Automorphy construction uses the condition of member Hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ConditionOfMemberHypotheses.lean#L25-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/ConditionOfMemberHypotheses.lean#L25-L29

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_53.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowRatW
import Definitions.hex_bd.hex_51.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_Hypotheses3
import Definitions.hex_91.hex_1a.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_MultiplicityCoverHypotheses
import Definitions.hex_f0.hex_19.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_ConditionOfMemberHypotheses
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiteralAutomorphy
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Col2
open GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw

theorem GlobalTheory.Mem.LiteralAutomorphy.condition_of_memberHypotheses (c : GlobalTheory.Published.DiscreteSeriesCover) (h1 : _root_.GlobalTheory.PrimIn.PublishedThetaConditionTheorems)
    (h3 : GlobalTheory.Published.HeckeLPartialContinuation) (m : MultL) (r : RowRatW) : _root_.GlobalTheory.Mem.Top.Bl.MultiplicityCoverHypotheses := by sorry

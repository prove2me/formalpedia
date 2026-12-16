-- Prove2me | Theorems.hex_89.hex_16.Thm_GlobalTheory_T_surjectivity_from_all_estimates
-- name    : GlobalTheory.T.surjectivity_from_all_estimates
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:42:37.677974+00:00
-- url     : https://prove2.me/theorems/8916c7d7-7d8d-592f-bea5-68c39d3be02d
-- title:
--   T: surjectivity from all estimates
-- statement:
--   The T construction uses the surjectivity from all estimates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectivityFromAllEstimatesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SurjectivityFromAllEstimatesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_d1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectivityFromAllEstimates
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_f5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectivityFromAllEstimatesStatement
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
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.surjectivity_from_all_estimates : RunsSt → RatSt → GeoSt → (AtRec fun _ _ _ _ _ _ O => GlobalTheory.TraceClassRank.RankAtPlaces O) → TwistSt → ShareSt → BadSt → ExpSt → PageSt → OntoX := by sorry

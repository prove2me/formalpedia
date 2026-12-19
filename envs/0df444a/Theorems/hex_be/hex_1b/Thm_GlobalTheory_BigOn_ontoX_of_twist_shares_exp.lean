-- Prove2me | Theorems.hex_be.hex_1b.Thm_GlobalTheory_BigOn_ontoX_of_twist_shares_exp
-- name    : GlobalTheory.BigOn.ontoX_of_twist_shares_exp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:20:08.563052+00:00
-- url     : https://prove2.me/theorems/be1b50b8-ecf9-5e33-859a-6a5ee3389ac5
-- title:
--   Big On: onto X of twist shares exp
-- statement:
--   The Big On construction uses the onto X of twist shares exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OntoXOfTwistSharesExp.lean#L21-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OntoXOfTwistSharesExp.lean#L21-L25

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OnWithOfIsEmpty
import Definitions.hex_f5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectivityFromAllEstimatesStatement
import Definitions.hex_c2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunsEstimateStatementStatement
import Definitions.hex_2a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalEstimateStatementStatement
import Definitions.hex_9a.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFromPageEstimateStatement
import Definitions.hex_1b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankAtPlacesFromComparisonStatement
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximumEstimateStatementStatement
import Definitions.hex_3b.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComparisonOffTypePlacesStatement
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PageEstimateStatementStatement
import Definitions.hex_31.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OntoXOfTwistSharesExp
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
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
open GlobalTheory GlobalTheory.BigOn

theorem GlobalTheory.BigOn.ontoX_of_twist_shares_exp : ExportSt → TwistSt → ShareSt → BadSt → ExpSt → OntoX := by sorry

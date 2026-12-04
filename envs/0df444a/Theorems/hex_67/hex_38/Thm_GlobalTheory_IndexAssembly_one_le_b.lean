-- Prove2me | Theorems.hex_67.hex_38.Thm_GlobalTheory_IndexAssembly_one_le_b
-- name    : GlobalTheory.IndexAssembly.one_le_b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:58:06.152149+00:00
-- url     : https://prove2.me/theorems/67380ab5-c356-518b-989c-eababf9cee93
-- title:
--   Index Assembly: one le b
-- statement:
--   The Index Assembly construction uses the one le b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThreeLeScaleOfPowBound.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThreeLeScaleOfPowBound.lean#L54-L55

import Mathlib
import Definitions.hex_97.hex_71.Def_Development_AutomorphicArithmetic_CMTraceForms_CmDatumSmallPrimesLogBoundsOfParams
import Definitions.hex_dd.hex_30.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONPage
import Definitions.hex_5e.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Jets_NotRunTiesZeroSteps
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_02.hex_13.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RunWeightsSum
import Definitions.hex_a6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeLeScaleOfPowBound
import Theorems.hex_2a.hex_ee.Thm_Formalism_L2_Indef_Tree_OnPage_one_le_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndexAssembly
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.L2.Indef.Tree.OnPage GlobalTheory.RunDepth
variable {D : D7} {L : SizeData₂ D} {Pm : ParameterChoice' D L}

theorem GlobalTheory.IndexAssembly.one_le_b (L : SizeData₂ D) : 1 ≤ L.sc.b := by sorry

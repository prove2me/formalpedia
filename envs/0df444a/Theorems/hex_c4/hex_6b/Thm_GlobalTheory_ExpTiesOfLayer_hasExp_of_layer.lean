-- Prove2me | Theorems.hex_c4.hex_6b.Thm_GlobalTheory_ExpTiesOfLayer_hasExp_of_layer
-- name    : GlobalTheory.ExpTiesOfLayer.hasExp_of_layer
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T22:32:41.918796+00:00
-- url     : https://prove2.me/theorems/c46b4806-3963-50c8-bc05-157133b7db67
-- title:
--   Exp Ties Of Layer: has Exp of layer
-- statement:
--   The Exp Ties Of Layer construction uses the has Exp of layer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HasExpOfLayer.lean#L10-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HasExpOfLayer.lean#L10-L24

import Mathlib
import Definitions.hex_d4.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RootsOfUnityRingLeWittIntegers
import Definitions.hex_49.hex_06.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_OntoAlong
import Definitions.hex_33.hex_04.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasExpOfLayer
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links GlobalTheory.FinalJoin2 GlobalTheory.AtMember GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.Plug GlobalTheory.PlugPt
open GlobalTheory GlobalTheory.ExpTiesOfLayer
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.ExpTiesOfLayer.hasExp_of_layer : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL), HasExp (GlobalTheory.HeightCounting.NE hL) ∧ ∀ (E : NExt hL), (∀ K B f T w Z Wt p0 t nch n xd c, E K B f T w Z Wt p0 t nch n xd c → Nonempty (GlobalTheory.HeightCounting.NE hL K B f T w Z Wt p0 t nch n xd c)) → HasExp E := by sorry

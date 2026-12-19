-- Prove2me | Theorems.hex_71.hex_1e.Thm_GlobalTheory_Mem_Col2_TC_formsMap_at_every_trueColumnMember
-- name    : GlobalTheory.Mem.Col2.TC.formsMap_at_every_trueColumnMember
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:00:09.693473+00:00
-- url     : https://prove2.me/theorems/711ed02d-8783-53b0-b062-534a73fc0d48
-- title:
--   TC: forms Map at every true Column Member
-- statement:
--   The TC construction uses the forms Map at every true Column Member property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FormsMapAtEveryTrueColumnMember.lean#L15-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FormsMapAtEveryTrueColumnMember.lean#L15-L26

import Mathlib
import Definitions.hex_8b.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StdLvPr
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_e3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsMapOfSymmetricComparisonLowerMapFiniteChar
import Definitions.hex_fc.hex_27.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStandardColumnComparisonsTrueColumns
import Definitions.hex_93.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LowerMapTie
import Definitions.hex_c6.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ChiLastStepFiniteOrderSymTie
import Definitions.hex_82.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsPrimitiveRootsCoeffFieldTrueColumns
import Definitions.hex_9a.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BranchingNormIdentityTrueColumnsMembers
import Definitions.hex_da.hex_50.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FormsMapAtEveryTrueColumnMember
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC

theorem GlobalTheory.Mem.Col2.TC.formsMap_at_every_trueColumnMember : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws)
    (Z : TC.Later B (I.cols l)) (u : (I.rec7 l Z).what₂.Word), Formalism.MainNotions.product_first_zeroth_parts.Conclusion6 (I.rec7 l Z) u := by sorry

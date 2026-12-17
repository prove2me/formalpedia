-- Prove2me | Theorems.hex_ae.hex_52.Thm_P2M_PositivityTheory_Rg_BcB_F_RS_ordL_div__62a4a6625378
-- name    : P2M_PositivityTheory_Rg_BcB_F_RS_ordL_div__62a4a6625378
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:41:19.139336+00:00
-- url     : https://prove2.me/theorems/ae52e9a4-e01c-533c-b654-30f1a0ef9c56
-- title:
--   P2 M Positivity Theory Rg Bc B F RS ord L div  62a4a6625378: P2 M Positivity Theory Rg Bc B F RS ord L div  62a4a6625378
-- statement:
--   The P2 M Positivity Theory Rg Bc B F RS ord L div  62a4a6625378 construction uses the P2 M Positivity Theory Rg Bc B F RS ord L div  62a4a6625378 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/PCtSat.lean#L45-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/LocalSeparation/PCtSat.lean#L45-L49

import Definitions.hex_bc.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_PCtSatB
import Definitions.hex_64.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryHeckeCharCMLocKNonsplitEqNegOnePow
import Definitions.hex_32.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevOpParabEqLevOpCt
import Definitions.hex_e1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockLevelsTwistedConstantTermSplitPlace
import Definitions.hex_f1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SatakeParameterSphericalProductSpehQuotients
import Definitions.hex_27.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSatEqOfIsCT
import Definitions.hex_66.hex_27.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LocalSeparation_PCtSat
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun Formalism.L2.Host
open PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_F_RS_ordL_div__62a4a6625378 {w : Pl E} {x y : w.adicCompletion E} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordL (x / y) = ordL x - ordL y := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«RS».«ordL_div'» := P2M_PositivityTheory_Rg_BcB_F_RS_ordL_div__62a4a6625378

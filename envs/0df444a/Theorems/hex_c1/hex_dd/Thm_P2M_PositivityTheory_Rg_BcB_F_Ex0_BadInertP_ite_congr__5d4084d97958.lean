-- Prove2me | Theorems.hex_c1.hex_dd.Thm_P2M_PositivityTheory_Rg_BcB_F_Ex0_BadInertP_ite_congr__5d4084d97958
-- name    : P2M_PositivityTheory_Rg_BcB_F_Ex0_BadInertP_ite_congr__5d4084d97958
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:00:03.03223+00:00
-- url     : https://prove2.me/theorems/c1ddbd9c-cb27-59b8-9d3a-6a40679f3134
-- title:
--   P2 M Positivity Theory Rg Bc B F Ex0 Bad Inert P ite congr  5d4084d97958: P2 M Positivity Theory Rg Bc B F Ex0 Bad Inert P ite congr  5d4084d97958
-- statement:
--   The P2 M Positivity Theory Rg Bc B F Ex0 Bad Inert P ite congr  5d4084d97958 construction uses the P2 M Positivity Theory Rg Bc B F Ex0 Bad Inert P ite congr  5d4084d97958 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/QuadraticCharacterNorms/BadInert.lean#L27-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/QuadraticCharacterNorms/BadInert.lean#L27-L31

import Definitions.hex_ca.hex_d4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_BadEx2
import Definitions.hex_dc.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_SymIdx
import Definitions.hex_c9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableTwistedOrbitalIntegralIntegralNormCongruen
import Definitions.hex_3f.hex_3d.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_QuadraticCharacterNorms_BadInert
import Theorems.hex_43.hex_d2.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_ite
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_3e.hex_32.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CW_ite
import Theorems.hex_cb.hex_0d.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ite
import Theorems.hex_70.hex_20.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_ite
import Theorems.hex_76.hex_a0.Thm_Formalism_FourierDecayAlt_P_Qx6_IntJ_ite
import Theorems.hex_0f.hex_a4.Thm_GlobalTheory_GlEmbed_hQ
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun
open PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.Bc.ArchbcB.B
open PositivityTheory.Rg.BcB.F.Ex0
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Ex0 PositivityTheory.Rg.BcB.F.Ex0.BadInertP
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_F_Ex0_BadInertP_ite_congr__5d4084d97958 {P Q : Prop} {hP : Decidable P} {hQ : Decidable Q} (h : P ↔ Q) :
    @ite ℂ P hP 1 0 = @ite ℂ Q hQ 1 0 := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«Ex0».«BadInertP».«ite_congr'» := P2M_PositivityTheory_Rg_BcB_F_Ex0_BadInertP_ite_congr__5d4084d97958

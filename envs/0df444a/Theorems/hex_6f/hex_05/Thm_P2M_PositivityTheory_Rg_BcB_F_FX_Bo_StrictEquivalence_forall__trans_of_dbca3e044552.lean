-- Prove2me | Theorems.hex_6f.hex_05.Thm_P2M_PositivityTheory_Rg_BcB_F_FX_Bo_StrictEquivalence_forall__trans_of_dbca3e044552
-- name    : P2M_PositivityTheory_Rg_BcB_F_FX_Bo_StrictEquivalence_forall__trans_of_dbca3e044552
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-17T23:50:21.605286+00:00
-- url     : https://prove2.me/theorems/6f053949-6419-5d55-8baf-53c6f8c25e75
-- title:
--   P2 M Positivity Theory Rg Bc B F FX Bo Strict Equivalence forall  trans of dbca3e044552: P2 M Positivity Theory Rg Bc B F FX Bo Strict Equivalence forall  trans of dbca3e044552
-- statement:
--   The P2 M Positivity Theory Rg Bc B F FX Bo Strict Equivalence forall  trans of dbca3e044552 construction uses the P2 M Positivity Theory Rg Bc B F FX Bo Strict Equivalence forall  trans of dbca3e044552 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IntertwiningCandidates/StrictEqv.lean#L47-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/StrictJoinCandidates/IntertwiningCandidates/StrictEqv.lean#L47-L51

import Definitions.hex_f6.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_StrictJoin
import Definitions.hex_da.hex_55.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_LocalCompatibilityGL_FixedMonoBo
import Definitions.hex_99.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_StrictJoinCandidates_IntertwiningCandidates_StrictEqv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.BcB.SpectralAccumulation
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FX PositivityTheory.Rg.BcB.F.FX.Bo
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.RS
open PositivityTheory.Rg.BcB.F.FX.Bo.StrictEquivalence
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem P2M_PositivityTheory_Rg_BcB_F_FX_Bo_StrictEquivalence_forall__trans_of_dbca3e044552 {α : Type} {R : α → α → Prop} (hR : ∀ x y z, R x y → R y z → R x z) :
    ∀ {l l' l'' : List α}, List.Forall₂ R l l' → List.Forall₂ R l' l'' → List.Forall₂ R l l''
  := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«FX».«Bo».«StrictEquivalence».«forall₂_trans_of» := P2M_PositivityTheory_Rg_BcB_F_FX_Bo_StrictEquivalence_forall__trans_of_dbca3e044552

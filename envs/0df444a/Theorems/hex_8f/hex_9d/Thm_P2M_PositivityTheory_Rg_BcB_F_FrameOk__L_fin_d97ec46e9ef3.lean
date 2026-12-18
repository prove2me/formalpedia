-- Prove2me | Theorems.hex_8f.hex_9d.Thm_P2M_PositivityTheory_Rg_BcB_F_FrameOk__L_fin_d97ec46e9ef3
-- name    : P2M_PositivityTheory_Rg_BcB_F_FrameOk__L_fin_d97ec46e9ef3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:28:28.678504+00:00
-- url     : https://prove2.me/theorems/8f9de9fc-4ad5-5fde-b634-5a74e1042517
-- title:
--   P2 M Positivity Theory Rg Bc B F Frame Ok  L fin d97ec46e9ef3: P2 M Positivity Theory Rg Bc B F Frame Ok  L fin d97ec46e9ef3
-- statement:
--   The P2 M Positivity Theory Rg Bc B F Frame Ok  L fin d97ec46e9ef3 construction uses the P2 M Positivity Theory Rg Bc B F Frame Ok  L fin d97ec46e9ef3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/PStruct.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/AdelicHeckeBlocks/PStruct.lean#L77-L79

import Definitions.hex_93.hex_0e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameA
import Definitions.hex_05.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameL
import Definitions.hex_ec.hex_e4.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_Imports
import Definitions.hex_2a.hex_5e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_PStruct
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_22.hex_fa.Thm_GlobalTheory_NonGenericCompare_Match_hS
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelA GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory.Rg.BcB.F.FrameOk
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] blk_complete
variable {n a : ℕ} {l₁ : InfinitePlace E → DomWeight a} {l₂ : InfinitePlace E → DomWeight (n - a)}
  {μ₁ : Measure (GA E a)} {μ₂ : Measure (GA E (n - a))} {μa : Measure (G a)} {μb : Measure (G (n - a))}
  (A : Arch E a (n - a) l₁ l₂ μ₁ μ₂ μa μb) (d : LocData E n) (Sec : Set (Pl E))
variable {A d Sec}

theorem P2M_PositivityTheory_Rg_BcB_F_FrameOk__L_fin_d97ec46e9ef3 (hS : IsSection Sec) (hP : (↑d.P : Set (Pl E)) ⊆ Sec) {L : LM d.kap a (n - a)} (hL : L.Ok d.P) :
    IsFinM (ψL A d Sec L) := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«FrameOk».«ψL_fin» := P2M_PositivityTheory_Rg_BcB_F_FrameOk__L_fin_d97ec46e9ef3

-- Prove2me | Theorems.hex_cd.hex_a1.Thm_P2M_PositivityTheory_Rg_BcB_F_FA_finH_mul__af02c1b24472
-- name    : P2M_PositivityTheory_Rg_BcB_F_FA_finH_mul__af02c1b24472
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:31:21.388549+00:00
-- url     : https://prove2.me/theorems/cda1f0df-31ed-5bac-8721-0877fd96784b
-- title:
--   P2 M Positivity Theory Rg Bc B F FA fin H mul  af02c1b24472: P2 M Positivity Theory Rg Bc B F FA fin H mul  af02c1b24472
-- statement:
--   The P2 M Positivity Theory Rg Bc B F FA fin H mul  af02c1b24472 construction uses the P2 M Positivity Theory Rg Bc B F FA fin H mul  af02c1b24472 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LocalActionPowers/Pfmone.lean#L101-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/SatakeExponents/UniformizerValuations/FrameReading/LocalActionPowers/Pfmone.lean#L101-L103

import Definitions.hex_67.hex_08.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_FmTools
import Definitions.hex_82.hex_18.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_LocalActionPowers_Pfmone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcB.F.Tail
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.FA

theorem P2M_PositivityTheory_Rg_BcB_F_FA_finH_mul__af02c1b24472 {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ} (g h : Hf E a b) :
    finH (g * h) = finH g * finH h := by sorry

alias «PositivityTheory».«Rg».«BcB».«F».«FA».«finH_mul'» := P2M_PositivityTheory_Rg_BcB_F_FA_finH_mul__af02c1b24472

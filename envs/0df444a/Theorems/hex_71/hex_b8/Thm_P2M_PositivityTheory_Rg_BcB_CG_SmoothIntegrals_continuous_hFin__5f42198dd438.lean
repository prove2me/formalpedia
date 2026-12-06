-- Prove2me | Theorems.hex_71.hex_b8.Thm_P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_continuous_hFin__5f42198dd438
-- name    : P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_continuous_hFin__5f42198dd438
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:07:50.388508+00:00
-- url     : https://prove2.me/theorems/71b85492-aa21-5f8a-bee5-43868791aa34
-- title:
--   P2 M Positivity Theory Rg Bc B CG Smooth Integrals continuous h Fin  5f42198dd438: P2 M Positivity Theory Rg Bc B CG Smooth Integrals continuous h Fin  5f42198dd438
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG Smooth Integrals continuous h Fin  5f42198dd438 construction uses the P2 M Positivity Theory Rg Bc B CG Smooth Integrals continuous h Fin  5f42198dd438 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PSmooth.lean#L48-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PSmooth.lean#L48-L49

import Definitions.hex_42.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmoothB
import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_71.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open scoped ContDiff Classical
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.SmoothIntegrals
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_continuous_hFin__5f42198dd438 {a b : ℕ} : Continuous (hFin : H E a b → Hf E a b) := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«SmoothIntegrals».«continuous_hFin₀» := P2M_PositivityTheory_Rg_BcB_CG_SmoothIntegrals_continuous_hFin__5f42198dd438

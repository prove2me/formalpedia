-- Prove2me | Theorems.hex_66.hex_56.Thm_P2M_PositivityTheory_Rg_BcB_CG_Slice__B__B_9c459886a1ec
-- name    : P2M_PositivityTheory_Rg_BcB_CG_Slice__B__B_9c459886a1ec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:08:53.791014+00:00
-- url     : https://prove2.me/theorems/6656aee4-40a1-53f0-8b92-8a75334396be
-- title:
--   P2 M Positivity Theory Rg Bc B CG Slice  B  B 9c459886a1ec: P2 M Positivity Theory Rg Bc B CG Slice  B  B 9c459886a1ec
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG Slice  B  B 9c459886a1ec construction uses the P2 M Positivity Theory Rg Bc B CG Slice  B  B 9c459886a1ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/ContinuousOnFtB.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/ContinuousOnFtB.lean#L38-L44

import Definitions.hex_15.hex_65.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSliceB
import Definitions.hex_35.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_KernelDerivativeFarZero
import Definitions.hex_4f.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousOnFtB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH)
open scoped Classical InnerProductSpace
attribute [local instance] PositivityTheory.Rg.BcB.E.borelH
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.Slice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a b : ℕ}
variable {Ma : Mods E a} {Mb : Mods E b} {κ : Type} [Fintype κ]
variable [MeasurableSpace (G a)] [BorelSpace (G a)] [MeasurableSpace (G b)] [BorelSpace (G b)]
  [MeasurableSpace (Hf E a b)] [BorelSpace (Hf E a b)] {μa : Measure (G a)} [μa.IsHaarMeasure]
  {μb : Measure (G b)} [μb.IsHaarMeasure] {ν : Measure (Hf E a b)} [ν.IsHaarMeasure]

theorem P2M_PositivityTheory_Rg_BcB_CG_Slice__B__B_9c459886a1ec (v : InfinitePlace E) (t : G b) (r : RB E a b v) : σB v r * ιB v t = ιB v t * σB v r := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«Slice».«σB_ιB» := P2M_PositivityTheory_Rg_BcB_CG_Slice__B__B_9c459886a1ec

-- Prove2me | Theorems.hex_9e.hex_a8.Thm_P2M_PositivityTheory_Rg_BcB_CG_Slice_continuous__B_50c8e6ad9ea7
-- name    : P2M_PositivityTheory_Rg_BcB_CG_Slice_continuous__B_50c8e6ad9ea7
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:06:33.448993+00:00
-- url     : https://prove2.me/theorems/9ea84f4b-3bd3-536f-b0fe-e065e6cb018c
-- title:
--   P2 M Positivity Theory Rg Bc B CG Slice continuous  B 50c8e6ad9ea7: P2 M Positivity Theory Rg Bc B CG Slice continuous  B 50c8e6ad9ea7
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG Slice continuous  B 50c8e6ad9ea7 construction uses the P2 M Positivity Theory Rg Bc B CG Slice continuous  B 50c8e6ad9ea7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PSliceB.lean#L220-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PSliceB.lean#L220-L226

import Definitions.hex_6b.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSlice
import Definitions.hex_15.hex_65.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSliceB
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
open PositivityTheory.RgBcC.Bridge (along atW)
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
omit [BorelSpace (G a)] [BorelSpace (G b)] [BorelSpace (Hf E a b)]

theorem P2M_PositivityTheory_Rg_BcB_CG_Slice_continuous__B_50c8e6ad9ea7 (v : InfinitePlace E) : Continuous (ιB (a := a) (b := b) v) := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«Slice».«continuous_ιB» := P2M_PositivityTheory_Rg_BcB_CG_Slice_continuous__B_50c8e6ad9ea7

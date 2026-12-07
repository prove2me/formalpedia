-- Prove2me | Theorems.hex_4b.hex_a3.Thm_P2M_PositivityTheory_Rg_BcB_CG_Slice_tens___B_23f650d75b15
-- name    : P2M_PositivityTheory_Rg_BcB_CG_Slice_tens___B_23f650d75b15
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:06:58.17265+00:00
-- url     : https://prove2.me/theorems/4ba38c55-f60e-556b-859f-1749ea1b428b
-- title:
--   P2 M Positivity Theory Rg Bc B CG Slice tens   B 23f650d75b15: P2 M Positivity Theory Rg Bc B CG Slice tens   B 23f650d75b15
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG Slice tens   B 23f650d75b15 construction uses the P2 M Positivity Theory Rg Bc B CG Slice tens   B 23f650d75b15 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PSliceB.lean#L159-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/PSliceB.lean#L159-L166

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

theorem P2M_PositivityTheory_Rg_BcB_CG_Slice_tens___B_23f650d75b15 (v : InfinitePlace E) (ka : Kers Ma) (kb : Kers Mb) (ψ : Matrix κ κ (Hf E a b → ℂ))
    (i j : Io Ma Mb κ) (t : G b) (r : RB E a b v) :
    tens ka kb ψ i j (ιB v t * σB v r) = ent (Mb v) (kb v t.val) (i.1.2 v) (j.1.2 v) * cB v ka kb ψ i j r := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«Slice».«tens_ισB» := P2M_PositivityTheory_Rg_BcB_CG_Slice_tens___B_23f650d75b15

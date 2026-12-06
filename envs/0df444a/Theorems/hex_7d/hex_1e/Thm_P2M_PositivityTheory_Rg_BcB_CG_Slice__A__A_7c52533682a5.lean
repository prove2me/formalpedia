-- Prove2me | Theorems.hex_7d.hex_1e.Thm_P2M_PositivityTheory_Rg_BcB_CG_Slice__A__A_7c52533682a5
-- name    : P2M_PositivityTheory_Rg_BcB_CG_Slice__A__A_7c52533682a5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:01:57.198737+00:00
-- url     : https://prove2.me/theorems/7d1eed76-b8cd-57e0-ae8e-7f2430c20468
-- title:
--   P2 M Positivity Theory Rg Bc B CG Slice  A  A 7c52533682a5: P2 M Positivity Theory Rg Bc B CG Slice  A  A 7c52533682a5
-- statement:
--   The P2 M Positivity Theory Rg Bc B CG Slice  A  A 7c52533682a5 construction uses the P2 M Positivity Theory Rg Bc B CG Slice  A  A 7c52533682a5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/ContinuousOnFtA.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/HeckeFubiniCompatibility/ContinuousOnFtA.lean#L38-L46

import Definitions.hex_6b.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PSlice
import Definitions.hex_35.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_KernelDerivativeFarZero
import Definitions.hex_bf.hex_94.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_ContinuousOnFtA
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

theorem P2M_PositivityTheory_Rg_BcB_CG_Slice__A__A_7c52533682a5 (v : InfinitePlace E) (t : G a) (r : RA E a b v) : σA v r * ιA v t = ιA v t * σA v r := by sorry

alias «PositivityTheory».«Rg».«BcB».«CG».«Slice».«σA_ιA» := P2M_PositivityTheory_Rg_BcB_CG_Slice__A__A_7c52533682a5

-- Prove2me | Theorems.hex_a0.hex_12.Thm_P2M_GlobalTheory_BigDat_GraphHeis_symplO_nsmul__fbe1a7fb1ac3
-- name    : P2M_GlobalTheory_BigDat_GraphHeis_symplO_nsmul__fbe1a7fb1ac3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T19:59:36.979572+00:00
-- url     : https://prove2.me/theorems/a0129d64-c57f-5d03-b0ac-1f78798f4113
-- title:
--   P2 M Global Theory Big Dat Graph Heis sympl O nsmul  fbe1a7fb1ac3: P2 M Global Theory Big Dat Graph Heis sympl O nsmul  fbe1a7fb1ac3
-- statement:
--   The P2 M Global Theory Big Dat Graph Heis sympl O nsmul  fbe1a7fb1ac3 construction uses the P2 M Global Theory Big Dat Graph Heis sympl O nsmul  fbe1a7fb1ac3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxGraphGraphHeis.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxGraphGraphHeis.lean#L64-L67

import Mathlib
import Definitions.hex_6b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenPtSubset
import Definitions.hex_84.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxGraphGraphHeis
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.VacAny
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU GlobalTheory.WeilM
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA skewGram mulG colV adjV₁)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple Acts SInf At latAtV realAd evI)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.BigDat
noncomputable section
open GlobalTheory GlobalTheory.BigDat GlobalTheory.BigDat.GraphHeis
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
variable {D : D7}

theorem P2M_GlobalTheory_BigDat_GraphHeis_symplO_nsmul__fbe1a7fb1ac3 (S T : HSp D) (k : ℕ) (x y : WO S T) : symplO S T (k • x) y = symplO S T x (k • y) := by sorry

alias «GlobalTheory».«BigDat».«GraphHeis».«symplO_nsmul'» := P2M_GlobalTheory_BigDat_GraphHeis_symplO_nsmul__fbe1a7fb1ac3

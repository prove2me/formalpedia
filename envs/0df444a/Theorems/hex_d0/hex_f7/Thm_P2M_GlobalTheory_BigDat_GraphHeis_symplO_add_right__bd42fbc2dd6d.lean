-- Prove2me | Theorems.hex_d0.hex_f7.Thm_P2M_GlobalTheory_BigDat_GraphHeis_symplO_add_right__bd42fbc2dd6d
-- name    : P2M_GlobalTheory_BigDat_GraphHeis_symplO_add_right__bd42fbc2dd6d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:31:53.722999+00:00
-- url     : https://prove2.me/theorems/d0f76af5-2d7c-545d-8d42-3320660c51e5
-- title:
--   P2 M Global Theory Big Dat Graph Heis sympl O add right  bd42fbc2dd6d: P2 M Global Theory Big Dat Graph Heis sympl O add right  bd42fbc2dd6d
-- statement:
--   The P2 M Global Theory Big Dat Graph Heis sympl O add right  bd42fbc2dd6d construction uses the P2 M Global Theory Big Dat Graph Heis sympl O add right  bd42fbc2dd6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxGraphGraphHeis.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoxGraphGraphHeis.lean#L60-L62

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

theorem P2M_GlobalTheory_BigDat_GraphHeis_symplO_add_right__bd42fbc2dd6d (S T : HSp D) (x y y' : WO S T) : symplO S T x (y + y') = symplO S T x y + symplO S T x y' := by sorry

alias «GlobalTheory».«BigDat».«GraphHeis».«symplO_add_right'» := P2M_GlobalTheory_BigDat_GraphHeis_symplO_add_right__bd42fbc2dd6d

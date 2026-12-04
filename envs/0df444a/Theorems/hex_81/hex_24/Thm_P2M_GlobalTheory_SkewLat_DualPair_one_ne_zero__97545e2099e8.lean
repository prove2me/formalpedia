-- Prove2me | Theorems.hex_81.hex_24.Thm_P2M_GlobalTheory_SkewLat_DualPair_one_ne_zero__97545e2099e8
-- name    : P2M_GlobalTheory_SkewLat_DualPair_one_ne_zero__97545e2099e8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T13:46:45.040484+00:00
-- url     : https://prove2.me/theorems/8124df7f-8f57-5a7d-b20c-a2a651face0f
-- title:
--   P2 M Global Theory Skew Lat Dual Pair one ne zero  97545e2099e8: P2 M Global Theory Skew Lat Dual Pair one ne zero  97545e2099e8
-- statement:
--   The P2 M Global Theory Skew Lat Dual Pair one ne zero  97545e2099e8 construction uses the P2 M Global Theory Skew Lat Dual Pair one ne zero  97545e2099e8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledBlockSumSelfDualTraceSkewForm.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledBlockSumSelfDualTraceSkewForm.lean#L81-L82

import Mathlib
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_85.hex_ad.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UnitaryConjugation
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_a3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTriple
import Definitions.hex_de.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareStanding
import Definitions.hex_9b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemPairLat
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_bb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBlockSumSelfDualTraceSkewForm
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ alpha beta Num skewGram blk conjU)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SkewLat GlobalTheory.SkewLat.DualPair
variable {D : D7}

theorem P2M_GlobalTheory_SkewLat_DualPair_one_ne_zero__97545e2099e8 : (1 : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) ≠ 0 := by sorry

alias «GlobalTheory».«SkewLat».«DualPair».«one_ne_zero'» := P2M_GlobalTheory_SkewLat_DualPair_one_ne_zero__97545e2099e8

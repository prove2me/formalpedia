-- Prove2me | Theorems.hex_c5.hex_17.Thm_P2M_GlobalTheory_SliceLine_symplO_zero_right__a6d5f477a02a
-- name    : P2M_GlobalTheory_SliceLine_symplO_zero_right__a6d5f477a02a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T22:29:42.362243+00:00
-- url     : https://prove2.me/theorems/c5173083-c7d6-5bc5-a073-14494d386c57
-- title:
--   P2 M Global Theory Slice Line sympl O zero right  a6d5f477a02a: P2 M Global Theory Slice Line sympl O zero right  a6d5f477a02a
-- statement:
--   The P2 M Global Theory Slice Line sympl O zero right  a6d5f477a02a construction uses the P2 M Global Theory Slice Line sympl O zero right  a6d5f477a02a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalModelRestrictedToLineSlice.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalModelRestrictedToLineSlice.lean#L78-L79

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_4c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunctionProductsSlicesOrthogonalDecompositi
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdFnMemSB
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalModelRestrictedToLineSlice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SliceLine
open GlobalTheory.MixModel.OrthDec GlobalTheory.LocFlat.CFac
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)

theorem P2M_GlobalTheory_SliceLine_symplO_zero_right__a6d5f477a02a (S T : HSp D) (x : WO S T) : symplO S T x 0 = 0 := by sorry

alias «GlobalTheory».«SliceLine».«symplO_zero_right'» := P2M_GlobalTheory_SliceLine_symplO_zero_right__a6d5f477a02a

-- Prove2me | Theorems.hex_c5.hex_61.Thm_P2M_GlobalTheory_SliceModel___mul_right_9b5198f80047
-- name    : P2M_GlobalTheory_SliceModel___mul_right_9b5198f80047
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:26:24.569005+00:00
-- url     : https://prove2.me/theorems/c561461e-c3d5-5303-bdbe-f7afe6292914
-- title:
--   P2 M Global Theory Slice Model   mul right 9b5198f80047: P2 M Global Theory Slice Model   mul right 9b5198f80047
-- statement:
--   The P2 M Global Theory Slice Model   mul right 9b5198f80047 construction uses the P2 M Global Theory Slice Model   mul right 9b5198f80047 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsLocalModelSliceSourceLine.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsLocalModelSliceSourceLine.lean#L24-L25

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_4c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaFunctionProductsSlicesOrthogonalDecompositi
import Definitions.hex_53.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ProdFnMemSB
import Definitions.hex_c4.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLocalModelSliceSourceLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.SeeSaw GlobalTheory.LocMod
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SliceModel
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)

theorem P2M_GlobalTheory_SliceModel___mul_right_9b5198f80047 (x : k) (z : AE D) : p.ι x * z = p.ι (x * p.π z) := by sorry

alias «GlobalTheory».«SliceModel».«ι_mul_right» := P2M_GlobalTheory_SliceModel___mul_right_9b5198f80047

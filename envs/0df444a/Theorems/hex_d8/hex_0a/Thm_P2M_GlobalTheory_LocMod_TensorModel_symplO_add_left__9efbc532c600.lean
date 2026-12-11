-- Prove2me | Theorems.hex_d8.hex_0a.Thm_P2M_GlobalTheory_LocMod_TensorModel_symplO_add_left__9efbc532c600
-- name    : P2M_GlobalTheory_LocMod_TensorModel_symplO_add_left__9efbc532c600
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T15:41:24.370357+00:00
-- url     : https://prove2.me/theorems/d80ad1c8-0d80-5979-9c67-ec55758039d5
-- title:
--   P2 M Global Theory Loc Mod Tensor Model sympl O add left  9efbc532c600: P2 M Global Theory Loc Mod Tensor Model sympl O add left  9efbc532c600
-- statement:
--   The P2 M Global Theory Loc Mod Tensor Model sympl O add left  9efbc532c600 construction uses the P2 M Global Theory Loc Mod Tensor Model sympl O add left  9efbc532c600 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsLocalModelTensorWithHalfFunction.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IsLocalModelTensorWithHalfFunction.lean#L20-L23

import Mathlib
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TiedAt
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_d6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsLocalModelTensorWithHalfFunction
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.AdForm GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.TensorModel
variable {D : D7}

theorem P2M_GlobalTheory_LocMod_TensorModel_symplO_add_left__9efbc532c600 (S T : HSp D) (x x' y : WO S T) :
    symplO S T (x + x') y = symplO S T x y + symplO S T x' y := by sorry

alias «GlobalTheory».«LocMod».«TensorModel».«symplO_add_left'» := P2M_GlobalTheory_LocMod_TensorModel_symplO_add_left__9efbc532c600

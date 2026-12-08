-- Prove2me | Theorems.hex_95.hex_97.Thm_P2M_GlobalTheory_LocMod_BoxModel_hO_add_left__3dd106fea224
-- name    : P2M_GlobalTheory_LocMod_BoxModel_hO_add_left__3dd106fea224
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T22:19:35.107099+00:00
-- url     : https://prove2.me/theorems/9597a7d1-f218-5860-9339-9d4724767325
-- title:
--   P2 M Global Theory Loc Mod Box Model h O add left  3dd106fea224: P2 M Global Theory Loc Mod Box Model h O add left  3dd106fea224
-- statement:
--   The P2 M Global Theory Loc Mod Box Model h O add left  3dd106fea224 construction uses the P2 M Global Theory Loc Mod Box Model h O add left  3dd106fea224 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalModelBoxProductOrthogonalSumTarget.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalModelBoxProductOrthogonalSumTarget.lean#L71-L73

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_0c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanSchwartzBruhatProductEqTop
import Definitions.hex_52.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalModelBoxProductOrthogonalSumTarget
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
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.BoxModel
open GlobalTheory.LocFlat.CFac
variable {D : D7}

theorem P2M_GlobalTheory_LocMod_BoxModel_hO_add_left__3dd106fea224 (S T : HSp D) (x x' y : WO S T) : hO S T (x + x') y = hO S T x y + hO S T x' y := by sorry

alias «GlobalTheory».«LocMod».«BoxModel».«hO_add_left'» := P2M_GlobalTheory_LocMod_BoxModel_hO_add_left__3dd106fea224

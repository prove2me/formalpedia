-- Prove2me | Theorems.hex_7b.hex_9d.Thm_P2M_GlobalTheory_LocMod_BoxModel_symplO_add_left__cf7ffa7afdfb
-- name    : P2M_GlobalTheory_LocMod_BoxModel_symplO_add_left__cf7ffa7afdfb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:26:52.957723+00:00
-- url     : https://prove2.me/theorems/7b9d3946-1feb-586b-a239-f6342bb72ffc
-- title:
--   P2 M Global Theory Loc Mod Box Model sympl O add left  cf7ffa7afdfb: P2 M Global Theory Loc Mod Box Model sympl O add left  cf7ffa7afdfb
-- statement:
--   The P2 M Global Theory Loc Mod Box Model sympl O add left  cf7ffa7afdfb construction uses the P2 M Global Theory Loc Mod Box Model sympl O add left  cf7ffa7afdfb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalModelBoxProductOrthogonalSumTarget.lean#L75-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalModelBoxProductOrthogonalSumTarget.lean#L75-L77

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

theorem P2M_GlobalTheory_LocMod_BoxModel_symplO_add_left__cf7ffa7afdfb (S T : HSp D) (x x' y : WO S T) :
    symplO S T (x + x') y = symplO S T x y + symplO S T x' y := by sorry

alias «GlobalTheory».«LocMod».«BoxModel».«symplO_add_left'» := P2M_GlobalTheory_LocMod_BoxModel_symplO_add_left__cf7ffa7afdfb

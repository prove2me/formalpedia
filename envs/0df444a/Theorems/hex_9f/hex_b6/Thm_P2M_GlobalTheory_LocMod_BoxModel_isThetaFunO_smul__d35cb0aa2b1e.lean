-- Prove2me | Theorems.hex_9f.hex_b6.Thm_P2M_GlobalTheory_LocMod_BoxModel_isThetaFunO_smul__d35cb0aa2b1e
-- name    : P2M_GlobalTheory_LocMod_BoxModel_isThetaFunO_smul__d35cb0aa2b1e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T22:22:35.186104+00:00
-- url     : https://prove2.me/theorems/9fb6b735-cde7-5216-a143-287926c3cb13
-- title:
--   P2 M Global Theory Loc Mod Box Model is Theta Fun O smul  d35cb0aa2b1e: P2 M Global Theory Loc Mod Box Model is Theta Fun O smul  d35cb0aa2b1e
-- statement:
--   The P2 M Global Theory Loc Mod Box Model is Theta Fun O smul  d35cb0aa2b1e construction uses the P2 M Global Theory Loc Mod Box Model is Theta Fun O smul  d35cb0aa2b1e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalModelBoxProductOrthogonalSumTarget.lean#L103-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalModelBoxProductOrthogonalSumTarget.lean#L103-L113

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_61.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_AllPositions
import Definitions.hex_0c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpanSchwartzBruhatProductEqTop
import Definitions.hex_52.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalModelBoxProductOrthogonalSumTarget
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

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

theorem P2M_GlobalTheory_LocMod_BoxModel_isThetaFunO_smul__d35cb0aa2b1e {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} (c : ℂ) {f : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) : IsThetaFunO ψ S T (c • f) := by sorry

alias «GlobalTheory».«LocMod».«BoxModel».«isThetaFunO_smul'» := P2M_GlobalTheory_LocMod_BoxModel_isThetaFunO_smul__d35cb0aa2b1e

-- Prove2me | Theorems.hex_65.hex_c6.Thm_P2M_GlobalTheory_LocMod_BoxModel_isThetaFunO_add__8daf9c85f9f4
-- name    : P2M_GlobalTheory_LocMod_BoxModel_isThetaFunO_add__8daf9c85f9f4
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T22:22:33.799968+00:00
-- url     : https://prove2.me/theorems/65c6d558-65d7-56e7-a82e-57390d620c77
-- title:
--   P2 M Global Theory Loc Mod Box Model is Theta Fun O add  8daf9c85f9f4: P2 M Global Theory Loc Mod Box Model is Theta Fun O add  8daf9c85f9f4
-- statement:
--   The P2 M Global Theory Loc Mod Box Model is Theta Fun O add  8daf9c85f9f4 construction uses the P2 M Global Theory Loc Mod Box Model is Theta Fun O add  8daf9c85f9f4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalModelBoxProductOrthogonalSumTarget.lean#L90-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalModelBoxProductOrthogonalSumTarget.lean#L90-L101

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

theorem P2M_GlobalTheory_LocMod_BoxModel_isThetaFunO_add__8daf9c85f9f4 {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {f g : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (hg : IsThetaFunO ψ S T g) : IsThetaFunO ψ S T (f + g) := by sorry

alias «GlobalTheory».«LocMod».«BoxModel».«isThetaFunO_add'» := P2M_GlobalTheory_LocMod_BoxModel_isThetaFunO_add__8daf9c85f9f4

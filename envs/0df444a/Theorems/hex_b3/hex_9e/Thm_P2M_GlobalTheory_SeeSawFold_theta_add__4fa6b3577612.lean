-- Prove2me | Theorems.hex_b3.hex_9e.Thm_P2M_GlobalTheory_SeeSawFold_theta_add__4fa6b3577612
-- name    : P2M_GlobalTheory_SeeSawFold_theta_add__4fa6b3577612
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T01:31:25.083489+00:00
-- url     : https://prove2.me/theorems/b39e2143-7bc4-5a04-bd91-1f540cbe2eef
-- title:
--   P2 M Global Theory See Saw Fold theta add  4fa6b3577612: P2 M Global Theory See Saw Fold theta add  4fa6b3577612
-- statement:
--   The P2 M Global Theory See Saw Fold theta add  4fa6b3577612 construction uses the P2 M Global Theory See Saw Fold theta add  4fa6b3577612 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaConstMul.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaConstMul.lean#L13-L28

import Mathlib
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombAtSingleZero
import Definitions.hex_90.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastDat
import Definitions.hex_b4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaConstMul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.FinPl GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SymChain
noncomputable section
open GlobalTheory GlobalTheory.SeeSawFold
variable {D : D7}

theorem P2M_GlobalTheory_SeeSawFold_theta_add__4fa6b3577612 {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {f g : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) (hg : IsThetaFunO ψ S T g) : IsThetaFunO ψ S T (fun w => f w + g w) := by sorry

alias «GlobalTheory».«SeeSawFold».«theta_add'» := P2M_GlobalTheory_SeeSawFold_theta_add__4fa6b3577612

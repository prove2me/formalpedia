-- Prove2me | Theorems.hex_7b.hex_40.Thm_P2M_GlobalTheory_SeeSawFold_theta_const_mul__d94205cada9f
-- name    : P2M_GlobalTheory_SeeSawFold_theta_const_mul__d94205cada9f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T01:31:01.81262+00:00
-- url     : https://prove2.me/theorems/7b40af31-fe81-5f51-b15b-deedfbfe7987
-- title:
--   P2 M Global Theory See Saw Fold theta const mul  d94205cada9f: P2 M Global Theory See Saw Fold theta const mul  d94205cada9f
-- statement:
--   The P2 M Global Theory See Saw Fold theta const mul  d94205cada9f construction uses the P2 M Global Theory See Saw Fold theta const mul  d94205cada9f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaConstMul.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaConstMul.lean#L30-L41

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

theorem P2M_GlobalTheory_SeeSawFold_theta_const_mul__d94205cada9f {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {f : WO S T → ℂ}
    (a : ℂ) (hf : IsThetaFunO ψ S T f) : IsThetaFunO ψ S T (fun w => a * f w) := by sorry

alias «GlobalTheory».«SeeSawFold».«theta_const_mul'» := P2M_GlobalTheory_SeeSawFold_theta_const_mul__d94205cada9f

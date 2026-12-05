-- Prove2me | Theorems.hex_78.hex_a7.Thm_GlobalTheory_T_log_abs_eq_log_idele_module
-- name    : GlobalTheory.T.log_abs_eq_log_idele_module
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:37:05.518523+00:00
-- url     : https://prove2.me/theorems/78a74950-e5dd-5fb7-864d-0ba24ae9105f
-- title:
--   T: log abs eq log idele module
-- statement:
--   The T construction uses the log abs eq log idele module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogAbsEqLogIdeleModuleStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LogAbsEqLogIdeleModuleStatement.lean#L8-L9

import Mathlib
import Definitions.hex_7d.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsEqLogIdeleModule
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulEqOfRangeLe
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
import Definitions.hex_10.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LogAbsEqLogIdeleModuleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 GlobalTheory.CompanionTheory.TorusCh
open scoped Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_abs_eq_log_idele_module : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (s : (Ad E)ˣ), logAbs (s : Ad E) = Real.log (GroundTheory.Global.IdeleGroup.ideleModule E s : ℝ) := by sorry

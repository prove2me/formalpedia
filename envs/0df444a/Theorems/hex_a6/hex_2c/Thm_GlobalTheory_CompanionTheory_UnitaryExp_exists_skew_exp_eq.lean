-- Prove2me | Theorems.hex_a6.hex_2c.Thm_GlobalTheory_CompanionTheory_UnitaryExp_exists_skew_exp_eq
-- name    : GlobalTheory.CompanionTheory.UnitaryExp.exists_skew_exp_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:18:20.211772+00:00
-- url     : https://prove2.me/theorems/a62c3352-2145-50c3-9aae-9a5266df4d29
-- title:
--   Unitary Exp: exists skew exp eq
-- statement:
--   The Unitary Exp construction uses the exists skew exp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryExpSkewHermitian.lean#L80-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryExpSkewHermitian.lean#L80-L123

import Mathlib
import Definitions.hex_c8.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JBConjTranspose
import Definitions.hex_58.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHermitianSimultaneousDiag
import Definitions.hex_01.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryExpSkewHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset GlobalTheory.OpTrace GlobalTheory.AutomorphicL2Unitary GlobalTheory.LinRed GlobalTheory.CompanionTheory.GLK
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat G th IsThetaOp)
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitaryExp

theorem GlobalTheory.CompanionTheory.UnitaryExp.exists_skew_exp_eq (n : ℕ) (k : Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ X : Mat n, Xᴴ = -X ∧ uG k = expG X 1 := by sorry

-- Prove2me | Theorems.hex_d5.hex_54.Thm_GlobalTheory_CompanionTheory_UnitaryExp_exists_unitary_diag
-- name    : GlobalTheory.CompanionTheory.UnitaryExp.exists_unitary_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:18:19.63121+00:00
-- url     : https://prove2.me/theorems/d5549340-3c5e-554d-bf74-208b5cc73c63
-- title:
--   Unitary Exp: exists unitary diag
-- statement:
--   The Unitary Exp construction uses the exists unitary diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryExpSkewHermitian.lean#L12-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryExpSkewHermitian.lean#L12-L78

import Mathlib
import Definitions.hex_c8.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JBConjTranspose
import Definitions.hex_58.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutingHermitianSimultaneousDiag
import Definitions.hex_01.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryExpSkewHermitian
import Theorems.hex_83.hex_7d.Thm_Formalism_L2_Col_exists_unitary_diag
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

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

theorem GlobalTheory.CompanionTheory.UnitaryExp.exists_unitary_diag {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) (h1 : Kᴴ * K = 1) (h2 : K * Kᴴ = 1) :
    ∃ (V : Matrix (Fin n) (Fin n) ℂ) (z : Fin n → ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      Vᴴ * K * V = Matrix.diagonal z ∧ ∀ a, ‖z a‖ = 1 := by sorry

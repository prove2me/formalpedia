-- Prove2me | Theorems.hex_cb.hex_a9.Thm_GlobalTheory_T_skew_hermitian_diagonalizable
-- name    : GlobalTheory.T.skew_hermitian_diagonalizable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:00:23.843902+00:00
-- url     : https://prove2.me/theorems/cba93e70-5df6-55e4-909a-2e1f999eca7d
-- title:
--   T: skew hermitian diagonalizable
-- statement:
--   The T construction uses the skew hermitian diagonalizable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SkewHermitianDiagonalizableStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SkewHermitianDiagonalizableStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SkewHermitianDiagonalizable
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_dd.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SkewHermitianDiagonalizableStatement
import Theorems.hex_a8.hex_ea.Thm_PositivityTheory_Xgf_skew_hermitian_diagonalizable

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.skew_hermitian_diagonalizable : ∀ (R : Type) [CommRing R] [StarRing R] [Finite (MaximalSpectrum R)] (n : ℕ) (G : Matrix (Fin n) (Fin n) R), Gᴴ = -G → IsUnit G.det → (∀ m : Ideal R, m.IsMaximal → ∃ a : R, a - star a ∉ m) → ∃ T : Matrix (Fin n) (Fin n) R, IsUnit T.det ∧ (T * G * Tᴴ).IsDiag := by sorry

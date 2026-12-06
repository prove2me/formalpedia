-- Prove2me | Theorems.hex_7d.hex_e0.Thm_GlobalTheory_CompanionTheory_CommAlg_skewHermitian_congr_diag
-- name    : GlobalTheory.CompanionTheory.CommAlg.skewHermitian_congr_diag
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:37:13.781577+00:00
-- url     : https://prove2.me/theorems/7de018ab-c280-526c-a588-d849cfafe90f
-- title:
--   Comm Alg: skew Hermitian congr diag
-- statement:
--   The Comm Alg construction uses the skew Hermitian congr diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SkewHermitianDiagonalizable.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SkewHermitianDiagonalizable.lean#L10-L11

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_d3.hex_e5.Def_Development_WeilBound_CoreStatements_SesquilinearFractions_ExistsUnitValueSkewHermitian
import Definitions.hex_e0.hex_de.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SkewHermitianDiagonalizable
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CommAlg

theorem GlobalTheory.CompanionTheory.CommAlg.skewHermitian_congr_diag : ∀ (R : Type) [CommRing R] [StarRing R] [Finite (MaximalSpectrum R)] (n : ℕ) (G : Matrix (Fin n) (Fin n) R), Gᴴ = -G → IsUnit G.det → (∀ m : Ideal R, m.IsMaximal → ∃ a : R, a - star a ∉ m) → ∃ T : Matrix (Fin n) (Fin n) R, IsUnit T.det ∧ (T * G * Tᴴ).IsDiag := by sorry

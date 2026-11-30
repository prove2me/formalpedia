-- Prove2me | Theorems.hex_9e.hex_43.Thm_GlobalTheory_T_hilbertDiagonalRestriction_coeff_isAlgebraic
-- name    : GlobalTheory.T.hilbertDiagonalRestriction_coeff_isAlgebraic
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T12:33:41.754238+00:00
-- url     : https://prove2.me/theorems/9e43dc23-1059-5af1-989e-2869667bc60e
-- title:
--   T: hilbert Diagonal Restriction coeff is Algebraic
-- statement:
--   The T construction uses the hilbert Diagonal Restriction coeff is Algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDiagonalRestrictionCoeffIsAlgebraicStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertDiagonalRestrictionCoeffIsAlgebraicStatement.lean#L10-L11

import Mathlib
import Definitions.hex_4b.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDiagonalRestrictionCoeffIsAlgebraic
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_a7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDiagonalRestrictionCoeffIsAlgebraicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperHalfPlane GlobalTheory.HilbFam GlobalTheory.QFam
open GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization (Emb Frac latM qPow upperHalf cK omegaFactor IsPartialZeta HasExpansion)
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (iterD partialD)
open scoped Classical MatrixGroups nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hilbertDiagonalRestriction_coeff_isAlgebraic : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ) (𝔞 𝔟 : Frac F) (a₀ : ℂ) (a : F → ℂ) (x : F) (s N : ℕ) (κ : Emb F → ℕ) (c : ℕ → ℂ) (n : ℕ), k = 2 * s → IsCoef k 𝔞 𝔟 a₀ a → IsAlgebraic ℚ a₀ → (∀ m, IsAlgebraic ℚ (c m)) → IsAlgebraic ℚ (PowerSeries.coeff n (hser k N 𝔞 a x κ c)) := by sorry

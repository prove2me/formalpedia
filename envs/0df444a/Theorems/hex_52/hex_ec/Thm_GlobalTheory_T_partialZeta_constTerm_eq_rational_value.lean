-- Prove2me | Theorems.hex_52.hex_ec.Thm_GlobalTheory_T_partialZeta_constTerm_eq_rational_value
-- name    : GlobalTheory.T.partialZeta_constTerm_eq_rational_value
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T12:36:52.755581+00:00
-- url     : https://prove2.me/theorems/52ec3978-ff4c-4812-afe6-9e89edbf481a
-- title:
--   T: partial Zeta const Term eq rational value
-- statement:
--   The T construction uses the partial Zeta const Term eq rational value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialZetaConstTermEqRationalValueStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PartialZetaConstTermEqRationalValueStatement.lean#L10-L11

import Mathlib
import Definitions.hex_a8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaConstTermEqRationalValue
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasLevelStd
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_35.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialZetaConstTermEqRationalValueStatement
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

theorem GlobalTheory.T.partialZeta_constTerm_eq_rational_value : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ) (z : ClassGroup (𝓞 F) → ℚ) (C : ClassGroup (𝓞 F)) (Z : ℂ → ℂ), 1 ≤ k → ZetaVals k z → IsPartialZeta C Z → (2 : ℂ)⁻¹ ^ Module.finrank ℚ F * Z (1 - (k : ℂ)) = ((z C / 2 ^ Module.finrank ℚ F : ℚ) : ℂ) := by sorry

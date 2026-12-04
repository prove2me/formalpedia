-- Prove2me | Theorems.hex_90.hex_05.Thm_GlobalTheory_T_coeff_coboundaryOne_additive_eq_zero_of_degree
-- name    : GlobalTheory.T.coeff_coboundaryOne_additive_eq_zero_of_degree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:45:30.579984+00:00
-- url     : https://prove2.me/theorems/90054cd1-4df4-5c8b-aaad-e81e9e742eac
-- title:
--   T: coeff coboundary One additive eq zero of degree
-- statement:
--   The T construction uses the coeff coboundary One additive eq zero of degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCoboundaryOneAdditiveEqZeroOfDegreeStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCoboundaryOneAdditiveEqZeroOfDegreeStatement.lean#L8-L9

import Mathlib
import Definitions.hex_84.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffCoboundaryOneAdditiveEqZeroOfDegree
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_80.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffCoboundaryOneAdditiveEqZeroOfDegreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_coboundaryOne_additive_eq_zero_of_degree : ∀ (R : Type) [CommRing R] (d N : ℕ) (b : MvPowerSeries (Fin d) R), (∀ α : Fin d →₀ ℕ, α.degree = N → coeff α b = 0) → ∀ γ : Fin d ⊕ Fin d →₀ ℕ, γ.degree = N → coeff γ (cob1 (addLaw R d) b) = 0 := by sorry

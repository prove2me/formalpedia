-- Prove2me | Theorems.hex_83.hex_a0.Thm_GlobalTheory_Katz_coeff_cob1_addLaw_eq_zero_of_degree_eq
-- name    : GlobalTheory.Katz.coeff_cob1_addLaw_eq_zero_of_degree_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T17:08:56.112077+00:00
-- url     : https://prove2.me/theorems/83a09b40-52f7-576b-9788-df095c8fc3dd
-- title:
--   Katz: coeff cob1 add Law eq zero of degree eq
-- statement:
--   The Katz construction uses the coeff cob1 add Law eq zero of degree eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCoboundaryOneAdditiveEqZeroOfDegree.lean#L56-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCoboundaryOneAdditiveEqZeroOfDegree.lean#L56-L66

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_84.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffCoboundaryOneAdditiveEqZeroOfDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory GlobalTheory.Katz

theorem GlobalTheory.Katz.coeff_cob1_addLaw_eq_zero_of_degree_eq : ∀ (R : Type) [CommRing R] (d N : ℕ)
    (b : MvPowerSeries (Fin d) R), (∀ α : Fin d →₀ ℕ, α.degree = N → coeff α b = 0) →
    ∀ γ : Fin d ⊕ Fin d →₀ ℕ, γ.degree = N → coeff γ (cob1 (addLaw R d) b) = 0 := by sorry

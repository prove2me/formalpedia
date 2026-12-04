-- Prove2me | Theorems.hex_ce.hex_80.Thm_GlobalTheory_HomogCob_coeff_cob1_addLaw_eq_zero_of_degree_ne
-- name    : GlobalTheory.HomogCob.coeff_cob1_addLaw_eq_zero_of_degree_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:39:24.321795+00:00
-- url     : https://prove2.me/theorems/ce805fa1-f238-519c-9141-5a80643a171d
-- title:
--   Homog Cob: coeff cob1 add Law eq zero of degree ne
-- statement:
--   The Homog Cob construction uses the coeff cob1 add Law eq zero of degree ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L94-L99

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_e0.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveFormalGroupCoboundaryHomogeneous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HomogCob
variable {R : Type} [CommRing R]

theorem GlobalTheory.HomogCob.coeff_cob1_addLaw_eq_zero_of_degree_ne (d N : ℕ) (f : MvPowerSeries (Fin d) R)
    (hf : ∀ α : Fin d →₀ ℕ, α.degree ≠ N → coeff α f = 0) :
    ∀ γ : Fin d ⊕ Fin d →₀ ℕ, γ.degree ≠ N → coeff γ (cob1 (addLaw R d) f) = 0 := by sorry

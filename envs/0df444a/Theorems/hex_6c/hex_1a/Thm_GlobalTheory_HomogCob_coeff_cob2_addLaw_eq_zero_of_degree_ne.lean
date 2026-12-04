-- Prove2me | Theorems.hex_6c.hex_1a.Thm_GlobalTheory_HomogCob_coeff_cob2_addLaw_eq_zero_of_degree_ne
-- name    : GlobalTheory.HomogCob.coeff_cob2_addLaw_eq_zero_of_degree_ne
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:37:59.792306+00:00
-- url     : https://prove2.me/theorems/6c1a384d-6e74-5acb-ba90-b97ec0996b57
-- title:
--   Homog Cob: coeff cob2 add Law eq zero of degree ne
-- statement:
--   The Homog Cob construction uses the coeff cob2 add Law eq zero of degree ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L101-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L101-L118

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

theorem GlobalTheory.HomogCob.coeff_cob2_addLaw_eq_zero_of_degree_ne (d N : ℕ) (c : MvPowerSeries (Fin d ⊕ Fin d) R)
    (hc : ∀ α : Fin d ⊕ Fin d →₀ ℕ, α.degree ≠ N → coeff α c = 0) :
    ∀ γ : Fin d ⊕ (Fin d ⊕ Fin d) →₀ ℕ, γ.degree ≠ N → coeff γ (cob2 (addLaw R d) c) = 0 := by sorry

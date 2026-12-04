-- Prove2me | Theorems.hex_d4.hex_19.Thm_GlobalTheory_HomogCob_hom_pow
-- name    : GlobalTheory.HomogCob.hom_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:22.926193+00:00
-- url     : https://prove2.me/theorems/d41901cf-c0ba-5b60-bb63-125b0ef517a5
-- title:
--   Homog Cob: hom pow
-- statement:
--   The Homog Cob construction uses the hom pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L35-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L35-L40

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

theorem GlobalTheory.HomogCob.hom_pow {σ : Type} {g : MvPowerSeries σ R}
    (hg : ∀ e : σ →₀ ℕ, e.degree ≠ 1 → coeff e g = 0) (b : ℕ) :
    ∀ e : σ →₀ ℕ, e.degree ≠ b → coeff e (g ^ b) = 0 := by sorry

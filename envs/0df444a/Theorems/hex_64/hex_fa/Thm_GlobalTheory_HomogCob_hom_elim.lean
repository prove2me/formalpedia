-- Prove2me | Theorems.hex_64.hex_fa.Thm_GlobalTheory_HomogCob_hom_elim
-- name    : GlobalTheory.HomogCob.hom_elim
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:38:11.917507+00:00
-- url     : https://prove2.me/theorems/64fa944f-55db-53d1-befb-478ed9a404f7
-- title:
--   Homog Cob: hom elim
-- statement:
--   The Homog Cob construction uses the hom elim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L88-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L88-L92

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

theorem GlobalTheory.HomogCob.hom_elim {τ : Type} {d : ℕ} {u v : Fin d → MvPowerSeries τ R}
    (hu : ∀ s, ∀ e : τ →₀ ℕ, e.degree ≠ 1 → coeff e (u s) = 0)
    (hv : ∀ s, ∀ e : τ →₀ ℕ, e.degree ≠ 1 → coeff e (v s) = 0) :
    ∀ s, ∀ e : τ →₀ ℕ, e.degree ≠ 1 → coeff e (Sum.elim u v s) = 0 := by sorry

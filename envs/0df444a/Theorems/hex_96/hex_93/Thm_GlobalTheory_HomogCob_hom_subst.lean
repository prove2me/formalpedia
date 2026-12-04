-- Prove2me | Theorems.hex_96.hex_93.Thm_GlobalTheory_HomogCob_hom_subst
-- name    : GlobalTheory.HomogCob.hom_subst
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:05:15.94433+00:00
-- url     : https://prove2.me/theorems/96931804-06ef-5810-8629-d20adfa95bc4
-- title:
--   Homog Cob: hom subst
-- statement:
--   The Homog Cob construction uses the hom subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveFormalGroupCoboundaryHomogeneous.lean#L52-L63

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

theorem GlobalTheory.HomogCob.hom_subst {σ τ : Type} [Finite σ] {a : σ → MvPowerSeries τ R}
    (ha : ∀ s, ∀ e : τ →₀ ℕ, e.degree ≠ 1 → coeff e (a s) = 0) {N : ℕ} {f : MvPowerSeries σ R}
    (hf : ∀ e : σ →₀ ℕ, e.degree ≠ N → coeff e f = 0) :
    ∀ e : τ →₀ ℕ, e.degree ≠ N → coeff e (subst a f) = 0 := by sorry

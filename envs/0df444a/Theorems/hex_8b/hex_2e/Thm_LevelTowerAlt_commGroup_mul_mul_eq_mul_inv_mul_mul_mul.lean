-- Prove2me | Theorems.hex_8b.hex_2e.Thm_LevelTowerAlt_commGroup_mul_mul_eq_mul_inv_mul_mul_mul
-- name    : LevelTowerAlt.commGroup_mul_mul_eq_mul_inv_mul_mul_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:55:27.69966+00:00
-- url     : https://prove2.me/theorems/8b2ebead-ad1d-5539-8d02-0161b8407ccf
-- title:
--   Level Tower Alt: comm Group mul mul eq mul inv mul mul mul
-- statement:
--   The Level Tower Alt construction uses the comm Group mul mul eq mul inv mul mul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/CommGroupMulMulEqMulInvMulMulMul.lean#L61-L303
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/CommGroupMulMulEqMulInvMulMulMul.lean#L61-L303

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_3e.hex_1d.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_CommGroupMulMulEqMulInvMulMulMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open LevelTowerAlt
variable {O Λ : Type} [CommRing O] [AddCommGroup Λ] [Module O Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {form : Λ →ₗ[ℤ] Λ →ₗ[ℤ] ℤ} {I : Submodule O Λ}

theorem LevelTowerAlt.commGroup_mul_mul_eq_mul_inv_mul_mul_mul (hb : Function.Bijective form) (halt : ∀ x, form x x = 0) (hsat : IsSaturated I)
    (hiso : IsIsoSub form I) {M Λ' : Type} [AddCommGroup M] [Module O M] [AddCommGroup Λ'] [Module O Λ']
    (ι : M →ₗ[O] Λ) (π : M →ₗ[O] Λ') (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hr : ∀ x, (∀ y ∈ I, form x y = 0) ↔ ∃ m, ι m = x) (hk : ∀ m, π m = 0 ↔ ι m ∈ I) :
    ∃ (k : ℕ) (i : Fin k → Λ) (s : Λ' →ₗ[ℤ] Λ), LinearIndependent ℤ i ∧ (∀ b, i b ∈ I) ∧
      (∀ x ∈ I, ∃ c : Fin k → ℤ, x = ∑ b, c b • i b) ∧ Module.Free ℤ Λ' ∧ Module.Finite ℤ Λ' ∧
      Module.finrank ℤ Λ' + 2 * k = Module.finrank ℤ Λ ∧ (∀ z, ∀ y ∈ I, form (s z) y = 0) ∧
      (∀ x, (∀ y ∈ I, form x y = 0) → ∃ z, s z - x ∈ I) ∧ (∀ (a : O) z, s (a • z) - a • s z ∈ I) ∧
      Function.Bijective (form.compl₁₂ s s) := by sorry

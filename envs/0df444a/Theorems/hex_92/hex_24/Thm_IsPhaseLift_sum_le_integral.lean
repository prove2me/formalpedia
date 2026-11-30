-- Prove2me | Theorems.hex_92.hex_24.Thm_IsPhaseLift_sum_le_integral
-- name    : IsPhaseLift.sum_le_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:23:32.990422+00:00
-- url     : https://prove2.me/theorems/922493e3-ba21-51fa-8604-a90ccdb785c3
-- title:
--   Is Phase Lift: sum le integral
-- statement:
--   The Is Phase Lift construction uses the sum le integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5316-L5330
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L5316-L5330

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module Filter Topology Set Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ}

theorem IsPhaseLift.sum_le_integral (hn : finrank ℂ F = n) {V A : ℝ → F →L[ℂ] F} {b : ℝ}
    (hb : 0 ≤ b) {lam : Fin n → ℝ → ℝ} (hl : IsPhaseLift V A b lam)
    (hApos : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ RCLike.re ⟪x, A t x⟫_ℂ)
    (hAc : ContinuousOn A (Icc 0 b)) (J : Finset (Fin n)) :
    ∑ k ∈ J, lam k b ≤ ∫ t in (0 : ℝ)..b, (kyFan J.card (A t)).toReal := by sorry

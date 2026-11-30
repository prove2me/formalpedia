-- Prove2me | Theorems.hex_c2.hex_b2.Thm_lower_phases_finiteDim
-- name    : lower_phases_finiteDim
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:14.848486+00:00
-- url     : https://prove2.me/theorems/c2b21e2f-d8d2-5715-8d5a-f399fd8e5da9
-- title:
--   lower phases finite Dim: lower phases finite Dim
-- statement:
--   If `Im ⟨y, V(b) y⟩ < 0` on a
--   subspace `Y`, then for `p ≤ dim Y`, `π p ≤ ∫₀ᵇ Φ_p(A)`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6443-L6517
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainBase.lean#L6443-L6517

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open Module Set Metric Filter Topology Complex MeasureTheory
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

theorem lower_phases_finiteDim {V A : ℝ → F →L[ℂ] F} {b : ℝ} (hb : 0 ≤ b)
    (hVu : ∀ t ∈ Icc 0 b, V t ∈ unitary (F →L[ℂ] F)) (hV0 : V 0 = 1)
    (hVc : ContinuousOn V (Icc 0 b))
    (hVd : ∀ t ∈ Ico 0 b, HasDerivWithinAt V (I • (V t * A t)) (Ici t) t)
    (hAs : ∀ t ∈ Ico 0 b, IsSelfAdjoint (A t)) (hAc : ContinuousOn A (Icc 0 b))
    (hApos : ∀ t ∈ Icc 0 b, ∀ x, 0 ≤ RCLike.re ⟪x, A t x⟫_ℂ)
    (Y : Submodule ℂ F) (hY : ∀ y ∈ Y, y ≠ 0 → (⟪y, V b y⟫_ℂ).im < 0)
    {p : ℕ} (hp : p ≤ finrank ℂ Y) :
    ENNReal.ofReal (Real.pi * p) ≤ ∫⁻ t in Icc 0 b, kyFan p (A t) := by sorry

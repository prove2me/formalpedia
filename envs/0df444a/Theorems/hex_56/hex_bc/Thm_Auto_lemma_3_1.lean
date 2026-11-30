-- Prove2me | Theorems.hex_56.hex_bc.Thm_Auto_lemma_3_1
-- name    : Auto.lemma_3_1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:36:14.236137+00:00
-- url     : https://prove2.me/theorems/56bc4957-ea12-58c2-ade3-a5e7aa14c480
-- title:
--   Auto: lemma 3 1
-- statement:
--   **Lemma 3.1**: Schwartz functions whose Fourier transforms are supported in separated
--   thickened cone sectors satisfy the two ordered cancellation identities (1.2).
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L602-L620
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L602-L620

module
public import Mathlib
public import Definitions.hex_8f.hex_4e.Def_LeanSuperorthogonality_Auto_CDW
public import Definitions.hex_d1.hex_bd.Def_LeanSuperorthogonality_Auto_GWZ
set_option autoImplicit true
@[expose] public section
set_option linter.style.header false
@[expose] public noncomputable section
open Auto
open EuclideanSpace
open SchwartzMap FourierTransform MeasureTheory
open scoped Pointwise SchwartzMap
variable {a h : ℝ} {I₁ I₂ I₃ I₄ : Set ℝ}

theorem Auto.lemma_3_1 {N : ℕ} {a h : ℝ} (ha : 0 < a) (hh : 0 < h) {I : Fin N → Set ℝ}
    (hsep : ∀ m n : Fin N, m < n → ∀ s ∈ I m, ∀ t ∈ I n, 2 * h ≤ t - s)
    (g : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ n, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (g n)) ξ)
      ⊆ coneSector a h (I n))
    {i j k l : Fin N} (hij : i < j) (hjk : j < k) (hkl : k < l) :
    (∫ x, (g i x * g j x) * (starRingEnd ℂ) (g k x * g l x) = 0)
      ∧ (∫ x, (g i x * g l x) * (starRingEnd ℂ) (g j x * g k x) = 0) := by sorry

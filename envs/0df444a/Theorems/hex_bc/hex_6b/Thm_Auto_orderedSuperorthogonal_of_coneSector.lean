-- Prove2me | Theorems.hex_bc.hex_6b.Thm_Auto_orderedSuperorthogonal_of_coneSector
-- name    : Auto.orderedSuperorthogonal_of_coneSector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:47:06.660225+00:00
-- url     : https://prove2.me/theorems/bc6b93ca-f828-5eee-9a75-49d0eaed5d5d
-- title:
--   Auto: ordered Superorthogonal of cone Sector
-- statement:
--   **Lemma 3.1, packaged**: such a family satisfies the abstract hypothesis (1.2) of
--   Theorem 1.1, so Theorem 1.1 applies to it verbatim.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L624-L645
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L624-L645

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

theorem Auto.orderedSuperorthogonal_of_coneSector {N : ℕ} {a h : ℝ} (ha : 0 < a) (hh : 0 < h)
    {I : Fin N → Set ℝ}
    (hsep : ∀ m n : Fin N, m < n → ∀ s ∈ I m, ∀ t ∈ I n, 2 * h ≤ t - s)
    (g : Fin N → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ n, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (g n)) ξ)
      ⊆ coneSector a h (I n)) :
    OrderedSuperorthogonal (MeasureTheory.volume : MeasureTheory.Measure
      (EuclideanSpace ℝ (Fin 3))) (fun n x ↦ g n x) := by sorry

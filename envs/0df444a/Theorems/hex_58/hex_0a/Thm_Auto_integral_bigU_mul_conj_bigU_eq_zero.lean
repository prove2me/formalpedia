-- Prove2me | Theorems.hex_58.hex_0a.Thm_Auto_integral_bigU_mul_conj_bigU_eq_zero
-- name    : Auto.integral_bigU_mul_conj_bigU_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:49:44.337544+00:00
-- url     : https://prove2.me/theorems/580ae505-8123-5845-b9c4-fed575e295bf
-- title:
--   Auto: integral big U mul conj big U eq zero
-- statement:
--   **Scale orthogonality**: `U_s` and `U_{s'}` pair to zero when `s + 4 ≤ s'`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1518-L1589
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1518-L1589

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
open scoped Pointwise SchwartzMap ComplexConjugate

theorem Auto.integral_bigU_mul_conj_bigU_eq_zero {M : ℕ} {w : ℝ} (hw : 0 < w) {c : Fin M → ℝ}
    (hc : ∀ i j : Fin M, c j - c i = 11 * w * (((j : ℤ) - (i : ℤ) : ℤ) : ℝ))
    (f : Fin M → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ n, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (f n)) ξ)
      ⊆ capSector w (capInterval w (c n)))
    {s s' : ℕ} (hss : s + 4 ≤ s') :
    ∫ x, bigU (fun n x ↦ f n x) s x * conj (bigU (fun n x ↦ f n x) s' x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))) = 0 := by sorry

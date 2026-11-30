-- Prove2me | Theorems.hex_d3.hex_20.Thm_Auto_integral_normSq_sum_bigU_le
-- name    : Auto.integral_normSq_sum_bigU_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:52:24.49523+00:00
-- url     : https://prove2.me/theorems/d3205498-ac72-5898-b0e5-37d1a8bce618
-- title:
--   Auto: integral norm Sq sum big U le
-- statement:
--   **The `L²` bound for `U`**: at most seven of the `L` dyadic pieces can pair nontrivially
--   with any given one, so the almost-orthogonal sum loses only the factor `L`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1734-L1824
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1734-L1824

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
open MeasureTheory
open scoped ComplexConjugate
variable {α : Type*} [MeasurableSpace α]

theorem Auto.integral_normSq_sum_bigU_le {M : ℕ} {μ : Measure α} {f : Fin M → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) (h29 : ExtraCancellation μ f) (L : ℕ)
    (horth : ∀ s s' : ℕ, s + 4 ≤ s' → (∫ x, bigU f s x * conj (bigU f s' x) ∂μ) = 0) :
    (∫ x, ‖∑ s ∈ Finset.range L, bigU f s x‖ ^ 2 ∂μ)
      ≤ 7 * L * (2 * psiL1 * nrmS μ f ^ 2) ^ 2 := by sorry

-- Prove2me | Theorems.hex_85.hex_d2.Thm_Auto_norm_integral_bigU_mul_conj_bigU_le
-- name    : Auto.norm_integral_bigU_mul_conj_bigU_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:51:46.40513+00:00
-- url     : https://prove2.me/theorems/85d264bf-a10d-580e-97ab-5281eb4fb751
-- title:
--   Auto: norm integral big U mul conj big U le
-- statement:
--   Every pairing of two dyadic pieces is bounded by `(2 ‖𝓕⁻ψ‖_{L¹} ‖S‖₄²)²`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1708-L1730
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1708-L1730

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

theorem Auto.norm_integral_bigU_mul_conj_bigU_le {M : ℕ} {μ : Measure α} {f : Fin M → α → ℂ}
    (hf : OrderedSuperorthogonal μ f) (h29 : ExtraCancellation μ f) (s s' : ℕ) :
    ‖∫ x, bigU f s x * conj (bigU f s' x) ∂μ‖ ≤ (2 * psiL1 * nrmS μ f ^ 2) ^ 2 := by sorry

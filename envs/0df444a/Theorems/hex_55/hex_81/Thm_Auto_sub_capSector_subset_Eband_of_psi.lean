-- Prove2me | Theorems.hex_55.hex_81.Thm_Auto_sub_capSector_subset_Eband_of_psi
-- name    : Auto.sub_capSector_subset_Eband_of_psi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:50:12.648758+00:00
-- url     : https://prove2.me/theorems/5581c9ad-279c-4418-9f17-e84f730f9dbc
-- title:
--   Auto: sub cap Sector subset Eband of psi
-- statement:
--   A pair selected by `ψ` at scale `s` has its cap difference set inside the band `E_s`.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1484-L1515
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1484-L1515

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

theorem Auto.sub_capSector_subset_Eband_of_psi {M : ℕ} {w : ℝ} (hw : 0 < w) {c : Fin M → ℝ}
    (hc : ∀ i j : Fin M, c j - c i = 11 * w * (((j : ℤ) - (i : ℤ) : ℤ) : ℝ))
    {s : ℕ} {i j : Fin M}
    (hpsi : psi (((2:ℝ)⁻¹) ^ s * (((j : ℤ) - (i : ℤ) : ℤ) : ℝ)) ≠ 0) :
    capSector w (capInterval w (c i)) - capSector w (capInterval w (c j))
      ⊆ Eband (11 * w) s := by sorry

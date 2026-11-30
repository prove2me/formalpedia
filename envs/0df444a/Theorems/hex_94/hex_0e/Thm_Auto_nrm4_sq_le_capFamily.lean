-- Prove2me | Theorems.hex_94.hex_0e.Thm_Auto_nrm4_sq_le_capFamily
-- name    : Auto.nrm4_sq_le_capFamily
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:53:28.624435+00:00
-- url     : https://prove2.me/theorems/940ec49f-d67d-597a-abeb-f762e65ed2ac
-- title:
--   Auto: nrm4 sq le cap Family
-- statement:
--   **Theorem 1.4 for one residue class**: an arithmetic progression of `M` equal caps with
--   gap `11w` obeys the reverse square function estimate with the loss `(1 + log M)^{1/4}`,
--   here in the squared form and with `L = n + 1` dyadic scales.
--
--   Source: https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1849-L1951
-- source:
--   https://github.com/roos-j/lean-superorthogonality/blob/97b539920a2e141f1caa6d7be187bd878ff3c89e/LeanSuperorthogonality/Auto/GWZ.lean#L1849-L1951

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

theorem Auto.nrm4_sq_le_capFamily {M : ℕ} {w : ℝ} (hw : 0 < w) {c : Fin M → ℝ}
    (hc : ∀ i j : Fin M, c j - c i = 11 * w * (((j : ℤ) - (i : ℤ) : ℤ) : ℝ))
    (f : Fin M → 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hsupp : ∀ m, Function.support
      (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ (FourierTransform.fourier (f m)) ξ)
      ⊆ capSector w (capInterval w (c m)))
    {n : ℕ} (hMn : (M : ℝ) ≤ 2 ^ n) :
    nrm4 (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun x ↦ ∑ m, f m x) ^ 2
      ≤ (1 + 4 * psiL1 * Real.sqrt (7 * ((n : ℝ) + 1)))
          * nrmS (volume : Measure (EuclideanSpace ℝ (Fin 3))) (fun m x ↦ f m x) ^ 2 := by sorry

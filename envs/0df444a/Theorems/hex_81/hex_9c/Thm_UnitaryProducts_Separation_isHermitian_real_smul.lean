-- Prove2me | Theorems.hex_81.hex_9c.Thm_UnitaryProducts_Separation_isHermitian_real_smul
-- name    : UnitaryProducts.Separation.isHermitian_real_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:08:28.081042+00:00
-- url     : https://prove2.me/theorems/819cf7c8-47af-5514-aa71-a103fd33d217
-- title:
--   Separation: is Hermitian real smul
-- statement:
--   A real multiple of a Hermitian matrix is Hermitian (applied to $2\pi h$).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeparatedFrameBounds.lean#L29-L31
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeparatedFrameBounds.lean#L29-L31

module
public import Definitions.hex_24.hex_9d.Def_UnitaryProducts_Corrector_SeparatedFrameKernel
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator FourierTransform
open Complex MeasureTheory Set
noncomputable section
open UnitaryProducts UnitaryProducts.Separation
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Separation.isHermitian_real_smul {h : 𝕄} (hh : h.IsHermitian) (r : ℝ) :
    (r • h).IsHermitian := by sorry

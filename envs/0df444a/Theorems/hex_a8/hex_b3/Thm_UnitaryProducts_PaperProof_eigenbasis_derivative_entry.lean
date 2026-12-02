-- Prove2me | Theorems.hex_a8.hex_b3.Thm_UnitaryProducts_PaperProof_eigenbasis_derivative_entry
-- name    : UnitaryProducts.PaperProof.eigenbasis_derivative_entry
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:32:32.397802+00:00
-- url     : https://prove2.me/theorems/a8b3e634-8b88-5aca-9991-087c4483a292
-- title:
--   Paper Proof: eigenbasis derivative entry
-- statement:
--   Section 6, eigenvector rotation: differentiating an eigenbasis equation
--   identifies the off-diagonal derivative with the spectral difference times the
--   rotation of that basis. The diagonal derivative has no off-diagonal entries.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesProse.lean#L77-L107
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/ExamplesProse.lean#L77-L107

module
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_52.hex_c1.Def_UnitaryProducts_Prose_UnifiedQuadrature
public import Definitions.hex_5f.hex_d7.Def_UnitaryProducts_PaperProof_ExamplesProse
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator
open Set
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.PaperProof.eigenbasis_derivative_entry (H W D : ℝ → 𝕄) (Hd Wd : 𝕄)
    (eig deig : Fin d → ℂ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hH : HasDerivWithinAt H Hd (Icc 0 1) s)
    (hW : HasDerivWithinAt W Wd (Icc 0 1) s)
    (hD : HasDerivWithinAt D (Matrix.diagonal deig) (Icc 0 1) s)
    (heig : ∀ t ∈ Icc (0 : ℝ) 1, H t * W t = W t * D t)
    (hdiag : D s = Matrix.diagonal eig) (hunit : W s ∈ unitary 𝕄)
    {p q : Fin d} (hpq : p ≠ q) :
    (star (W s) * Hd * W s) p q =
      (eig q - eig p) * (star (W s) * Wd) p q := by sorry

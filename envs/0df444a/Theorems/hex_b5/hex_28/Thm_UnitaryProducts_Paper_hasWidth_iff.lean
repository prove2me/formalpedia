-- Prove2me | Theorems.hex_b5.hex_28.Thm_UnitaryProducts_Paper_hasWidth_iff
-- name    : UnitaryProducts.Paper.hasWidth_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:19:25.956486+00:00
-- url     : https://prove2.me/theorems/b5287161-5ff8-53cd-b08d-7e8f49e76735
-- title:
--   Paper: has Width iff
-- statement:
--   Spectral width on `[0,1]` is equivalent to the eigenvalue-difference bound at every time.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L67-L74
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Paper/Vocabulary.lean#L67-L74

module
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_78.hex_83.Def_UnitaryProducts_Paper_SpectralWindow
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
set_option autoImplicit true
@[expose] public section
public section
open Set Real Complex Filter
open UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.hasWidth_iff {H : ℝ → 𝕄} (hH : IsTimeDepHamiltonian H) {w : ℝ} :
    HasWidth H w ↔ ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w := by sorry

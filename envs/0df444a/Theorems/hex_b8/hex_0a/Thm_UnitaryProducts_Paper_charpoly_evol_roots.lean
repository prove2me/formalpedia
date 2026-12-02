-- Prove2me | Theorems.hex_b8.hex_0a.Thm_UnitaryProducts_Paper_charpoly_evol_roots
-- name    : UnitaryProducts.Paper.charpoly_evol_roots
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:33:22.920147+00:00
-- url     : https://prove2.me/theorems/b80a4ae1-ba85-5f12-a2e5-972dd2c0667c
-- title:
--   Paper: charpoly evol roots
-- statement:
--   The characteristic roots of `e^{-iΛ}`, with multiplicity, are the `e^{-iλ_i}`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/TrackedBandMultiplicity.lean#L30-L60
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/TrackedBandMultiplicity.lean#L30-L60

module
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_9b.hex_c5.Def_UnitaryProducts_Walks_TrackedBandMultiplicity
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.charpoly_evol_roots (Λ : 𝕄) (hΛ : Λ.IsHermitian) :
    (UnitaryProducts.evol Λ 1).charpoly.roots =
      Multiset.map (fun i ↦ Complex.exp (-I*(hΛ.eigenvalues i:ℂ))) Finset.univ.val := by sorry

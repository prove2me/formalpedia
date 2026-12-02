-- Prove2me | Theorems.hex_94.hex_ab.Thm_UnitaryProducts_hasFDerivAt_evol_one
-- name    : UnitaryProducts.hasFDerivAt_evol_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:18:09.180174+00:00
-- url     : https://prove2.me/theorems/94ab6970-a4e8-580d-89c7-94d498823ae2
-- title:
--   Unitary Products: has FDeriv At evol one
-- statement:
--   **`X ↦ e^{-iX}` is differentiable**, with differential `evolDeriv X₀` at a Hermitian `X₀`
--   (the second-order Duhamel expansion gives a quadratic remainder).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean#L143-L170
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean#L143-L170

module
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open scoped Real
open NormedSpace Complex Set MeasureTheory UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.hasFDerivAt_evol_one [NeZero d] {X₀ : 𝕄} (hX₀ : X₀.IsHermitian) :
    HasFDerivAt (fun X : 𝕄 ↦ evol X 1) (evolDeriv X₀) X₀ := by sorry

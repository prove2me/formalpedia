-- Prove2me | Theorems.hex_8b.hex_5e.Thm_UnitaryProducts_evolDeriv_apply
-- name    : UnitaryProducts.evolDeriv_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:18:00.366168+00:00
-- url     : https://prove2.me/theorems/8b5e6732-de49-5738-b081-bc0c2e4b49d0
-- title:
--   Unitary Products: evol Deriv apply
-- statement:
--   `evolDeriv` applied to `E`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean#L138-L139
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmDerivative.lean#L138-L139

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

theorem UnitaryProducts.evolDeriv_apply (X E : 𝕄) :
    evolDeriv X E = -I • (evol X 1 * phiSeries (I • adL X) E) := by sorry

-- Prove2me | Theorems.hex_c2.hex_5b.Thm_UnitaryProducts_continuous_evol
-- name    : UnitaryProducts.continuous_evol
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:16:52.739172+00:00
-- url     : https://prove2.me/theorems/c25b5f64-b19e-5712-a2c2-7ca2cacb14c9
-- title:
--   Unitary Products: continuous evol
-- statement:
--   The evolution operator is continuous in the time parameter.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeriesIdentity.lean#L32-L33
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/SeriesIdentity.lean#L32-L33

module
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
public import Definitions.hex_5d.hex_23.Def_UnitaryProducts_Evolution_DysonSeries
public import Definitions.hex_f7.hex_a4.Def_UnitaryProducts_Corrector_SeriesIdentity
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open Complex Set UnitaryProducts.Corrector MeasureTheory Real
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.continuous_evol (G : 𝕄) : Continuous (evol G) := by sorry

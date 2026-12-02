-- Prove2me | Theorems.hex_bc.hex_06.Thm_UnitaryProducts_tsum_apply_of_summable
-- name    : UnitaryProducts.tsum_apply_of_summable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:14:54.256277+00:00
-- url     : https://prove2.me/theorems/bc061acd-86c2-57f5-9943-ba908844bc15
-- title:
--   Unitary Products: tsum apply of summable
-- statement:
--   Evaluating a convergent series of operators term by term.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L268-L270
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L268-L270

module
public import Definitions.hex_41.hex_95.Def_UnitaryProducts_Corrector_ExponentialAverage
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_43.hex_71.Def_UnitaryProducts_Spectral_SinTheta
public import Definitions.hex_72.hex_7e.Def_UnitaryProducts_Corrector_Commutator
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set UnitaryProducts.Corrector
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.tsum_apply_of_summable {T : ℕ → 𝕄 →L[ℂ] 𝕄} (hT : Summable T) (E : 𝕄) :
    (∑' n, T n) E = ∑' n, (T n) E := by sorry

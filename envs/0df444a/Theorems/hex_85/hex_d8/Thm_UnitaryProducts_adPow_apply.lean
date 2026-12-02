-- Prove2me | Theorems.hex_85.hex_d8.Thm_UnitaryProducts_adPow_apply
-- name    : UnitaryProducts.adPow_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:14:23.108149+00:00
-- url     : https://prove2.me/theorems/85d84287-8fc8-502e-be2a-c20e3722307b
-- title:
--   Unitary Products: ad Pow apply
-- statement:
--   **The iterated commutator, expanded.**  `(i·ad_H)ⁿ E = ∑ₖ (-1)^{n-k} C(n,k) Xᵏ E X^{n-k}` with
--   `X = iH`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L134-L150
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L134-L150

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

theorem UnitaryProducts.adPow_apply (H : 𝕄) (n : ℕ) (E : 𝕄) :
    ((I • adL H) ^ n) E = ∑ k ∈ Finset.range (n + 1),
      (((-1 : ℂ)) ^ (n - k) * (n.choose k : ℂ)) • ((I • H) ^ k * E * (I • H) ^ (n - k)) := by sorry

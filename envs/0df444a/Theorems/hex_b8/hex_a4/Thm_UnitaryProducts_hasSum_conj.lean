-- Prove2me | Theorems.hex_b8.hex_a4.Thm_UnitaryProducts_hasSum_conj
-- name    : UnitaryProducts.hasSum_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:14:49.918155+00:00
-- url     : https://prove2.me/theorems/b8a46f25-9a9b-5261-9861-681d7fcd8ccb
-- title:
--   Unitary Products: has Sum conj
-- statement:
--   **The conjugation is the exponential of the adjoint map.**
--   `e^{iτH} E e^{-iτH} = ∑ τⁿ/n! (i·ad_H)ⁿ E`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L214-L218
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L214-L218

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

theorem UnitaryProducts.hasSum_conj [NeZero d] (H E : 𝕄) (τ : ℝ) :
    HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℂ)⁻¹ * (τ : ℂ) ^ n) • (((I • adL H) ^ n) E))
      (evol H (-τ) * E * evol H τ) := by sorry

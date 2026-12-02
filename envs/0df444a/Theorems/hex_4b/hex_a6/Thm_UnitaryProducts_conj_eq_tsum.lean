-- Prove2me | Theorems.hex_4b.hex_a6.Thm_UnitaryProducts_conj_eq_tsum
-- name    : UnitaryProducts.conj_eq_tsum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:14:49.331951+00:00
-- url     : https://prove2.me/theorems/4ba6c485-e826-5856-93c7-c420615c390a
-- title:
--   Unitary Products: conj eq tsum
-- statement:
--   **The conjugation is the exponential of the adjoint map**, as a Cauchy product of the two
--   exponential series.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L183-L210
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L183-L210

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

theorem UnitaryProducts.conj_eq_tsum (H E : 𝕄) (τ : ℝ) :
    evol H (-τ) * E * evol H τ
      = ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹ * (τ : ℂ) ^ n) • (((I • adL H) ^ n) E) := by sorry

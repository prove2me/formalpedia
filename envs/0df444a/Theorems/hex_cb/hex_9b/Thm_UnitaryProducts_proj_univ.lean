-- Prove2me | Theorems.hex_cb.hex_9b.Thm_UnitaryProducts_proj_univ
-- name    : UnitaryProducts.proj_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:14:04.565416+00:00
-- url     : https://prove2.me/theorems/cb9b93c9-5617-5509-aa75-059e79bd9440
-- title:
--   Unitary Products: proj univ
-- statement:
--   The projection onto the whole spectrum is the identity.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L88-L90
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Corrector/Commutator.lean#L88-L90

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

theorem UnitaryProducts.proj_univ (b : OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) (ev : Fin d → ℝ)
    (x : EuclideanSpace ℂ (Fin d)) : proj b ev Set.univ x = x := by sorry

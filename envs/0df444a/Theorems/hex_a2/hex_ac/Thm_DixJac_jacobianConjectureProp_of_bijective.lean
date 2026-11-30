-- Prove2me | Theorems.hex_a2.hex_ac.Thm_DixJac_jacobianConjectureProp_of_bijective
-- name    : DixJac.jacobianConjectureProp_of_bijective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:23:43.452256+00:00
-- url     : https://prove2.me/theorems/a2acdf05-ef1a-5d27-b5f0-ba99a8e7618f
-- title:
--   Dix Jac: jacobian Conjecture Prop of bijective
-- statement:
--   Bass, Connell and Wright: if every endomorphism of the Weyl algebra on `σ` is bijective, then
--   every polynomial self-map of `K^σ` with invertible Jacobian determinant has a polynomial
--   inverse.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Main.lean#L44-L82
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Main.lean#L44-L82

module
public import Definitions.hex_e9.hex_86.Def_DixJac_Construction
public import Definitions.hex_b1.hex_9a.Def_DixJac_Main
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial WeylAlgebra JacobianConjecture
open DixJac
variable {K : Type*} [Field K] [CharZero K]

theorem DixJac.jacobianConjectureProp_of_bijective {σ : Type*} [Fintype σ] [DecidableEq σ]
    (h : ∀ φ : WeylAlgebra K σ →ₐ[K] WeylAlgebra K σ, Function.Bijective φ) :
    JacobianConjectureProp K σ := by sorry

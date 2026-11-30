-- Prove2me | Theorems.hex_5a.hex_e8.Thm_DixJac_not_jacobianConjectureProp
-- name    : DixJac.not_jacobianConjectureProp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:30:45.913067+00:00
-- url     : https://prove2.me/theorems/5ae8d244-6c78-5b7b-b958-710e827aff84
-- title:
--   Dix Jac: not jacobian Conjecture Prop
-- statement:
--   The Jacobian conjecture is false on `Fin n` for every `n ≥ 3`.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Pad.lean#L100-L113
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Pad.lean#L100-L113

module
public import Definitions.hex_b1.hex_9a.Def_DixJac_Main
public import Definitions.hex_9a.hex_88.Def_DixJac_Pad
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial JacobianConjecture
open DixJac
variable {K : Type*} [Field K] {n : ℕ}

theorem DixJac.not_jacobianConjectureProp (hn : 3 ≤ n) : ¬ JacobianConjectureProp K (Fin n) := by sorry

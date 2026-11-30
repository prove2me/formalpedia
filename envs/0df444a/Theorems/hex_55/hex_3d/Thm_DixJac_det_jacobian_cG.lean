-- Prove2me | Theorems.hex_55.hex_3d.Thm_DixJac_det_jacobian_cG
-- name    : DixJac.det_jacobian_cG
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:23:43.562942+00:00
-- url     : https://prove2.me/theorems/553de3a0-f18b-5624-bd66-44aa86c24abd
-- title:
--   Dix Jac: det jacobian c G
-- statement:
--   The Dix Jac construction uses the det jacobian c G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Main.lean#L93-L101
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Main.lean#L93-L101

module
public import Definitions.hex_e9.hex_86.Def_DixJac_Construction
public import Definitions.hex_b1.hex_9a.Def_DixJac_Main
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial WeylAlgebra JacobianConjecture
open DixJac
variable {K : Type*} [Field K] [CharZero K]
omit [CharZero K]

theorem DixJac.det_jacobian_cG : (cG (K := K)).Jacobian.det = 1 := by sorry

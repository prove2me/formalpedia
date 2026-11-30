-- Prove2me | Theorems.hex_c9.hex_0c.Thm_DixJac_aeval_cG_eq
-- name    : DixJac.aeval_cG_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:23:43.466013+00:00
-- url     : https://prove2.me/theorems/c90c32ae-2fca-5086-a744-8f0fb56298ab
-- title:
--   Dix Jac: aeval c G eq
-- statement:
--   The Dix Jac construction uses the aeval c G eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Main.lean#L104-L107
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Main.lean#L104-L107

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

theorem DixJac.aeval_cG_eq :
    (cG (K := K)).aeval ![1, 0, (1 : K)] = (cG (K := K)).aeval ![0, 3, -71] := by sorry

-- Prove2me | Theorems.hex_84.hex_e1.Thm_DixJac_RegularFunction_comp_aeval
-- name    : DixJac.RegularFunction.comp_aeval
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:04:28.797796+00:00
-- url     : https://prove2.me/theorems/84e11051-3922-5348-aecf-45d2460b3ad4
-- title:
--   Regular Function: comp aeval
-- statement:
--   `aeval` is compatible with composition of regular functions.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean#L185-L191
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean#L185-L191

module
public import Mathlib
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
variable {k : Type*} [CommRing k]
variable {σ τ ι : Type*}
open MvPolynomial.RegularFunction

theorem DixJac.RegularFunction.comp_aeval
    {σ τ ι : Type*}
    (F : RegularFunction k σ τ) (G : RegularFunction k τ ι)
    (a : σ → k) : (F.comp G).aeval a = G.aeval (F.aeval a) := by sorry

alias «MvPolynomial».«RegularFunction».«comp_aeval» := DixJac.RegularFunction.comp_aeval

-- Prove2me | Theorems.hex_8b.hex_66.Thm_P2M_WeylAlgebra_y_commute___c794a12d848b
-- name    : P2M_WeylAlgebra_y_commute___c794a12d848b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:03:50.919218+00:00
-- url     : https://prove2.me/theorems/8b66cadc-6651-5c3a-9ff5-3588f3347c6c
-- title:
--   P2 M Weyl Algebra y commute   c794a12d848b: P2 M Weyl Algebra y commute   c794a12d848b
-- statement:
--   The P2 M Weyl Algebra y commute   c794a12d848b construction uses the P2 M Weyl Algebra y commute   c794a12d848b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L122-L123
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L122-L123

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
variable {R}
variable (R σ)
variable {R σ}

theorem P2M_WeylAlgebra_y_commute___c794a12d848b (i : σ) (p : MvPolynomial σ R) : Commute (y R i) (η R σ p) := by sorry

alias «WeylAlgebra».«y_commute_η» := P2M_WeylAlgebra_y_commute___c794a12d848b

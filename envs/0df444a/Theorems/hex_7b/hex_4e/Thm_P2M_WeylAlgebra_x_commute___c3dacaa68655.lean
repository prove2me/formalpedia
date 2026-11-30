-- Prove2me | Theorems.hex_7b.hex_4e.Thm_P2M_WeylAlgebra_x_commute___c3dacaa68655
-- name    : P2M_WeylAlgebra_x_commute___c3dacaa68655
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:56:18.116584+00:00
-- url     : https://prove2.me/theorems/7b4e250d-3ca8-5c9a-986f-dbac0ac6e60a
-- title:
--   P2 M Weyl Algebra x commute   c3dacaa68655: P2 M Weyl Algebra x commute   c3dacaa68655
-- statement:
--   The P2 M Weyl Algebra x commute   c3dacaa68655 construction uses the P2 M Weyl Algebra x commute   c3dacaa68655 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L119-L120
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L119-L120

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

theorem P2M_WeylAlgebra_x_commute___c3dacaa68655 (i : σ) (p : MvPolynomial σ R) : Commute (x R i) (ι R σ p) := by sorry

alias «WeylAlgebra».«x_commute_ι» := P2M_WeylAlgebra_x_commute___c3dacaa68655

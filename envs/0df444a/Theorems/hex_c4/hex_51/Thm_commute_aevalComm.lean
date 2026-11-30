-- Prove2me | Theorems.hex_c4.hex_51.Thm_commute_aevalComm
-- name    : commute_aevalComm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:03:44.420559+00:00
-- url     : https://prove2.me/theorems/c4518a66-7417-5767-9308-c8780c1abc3b
-- title:
--   commute aeval Comm: commute aeval Comm
-- statement:
--   An element commuting with every `f i` commutes with every polynomial in them.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L59-L64
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L59-L64

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
variable {R : Type*} [CommRing R] {σ : Type*} {A : Type*} [Ring A] [Algebra R A]
variable (f : σ → A) (h : ∀ i j, Commute (f i) (f j))

theorem commute_aevalComm {a : A} (ha : ∀ i, Commute a (f i)) (p : MvPolynomial σ R) :
    Commute a (aevalComm f h p) := by sorry

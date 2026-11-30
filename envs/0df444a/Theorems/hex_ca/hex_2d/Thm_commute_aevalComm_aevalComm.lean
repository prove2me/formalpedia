-- Prove2me | Theorems.hex_ca.hex_2d.Thm_commute_aevalComm_aevalComm
-- name    : commute_aevalComm_aevalComm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:56:16.366824+00:00
-- url     : https://prove2.me/theorems/ca2dbc5f-993a-5795-a4dd-f70f8e263485
-- title:
--   commute aeval Comm aeval Comm: commute aeval Comm aeval Comm
-- statement:
--   The commute aeval Comm aeval Comm construction uses the commute aeval Comm aeval Comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L66-L68
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L66-L68

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
variable {R : Type*} [CommRing R] {σ : Type*} {A : Type*} [Ring A] [Algebra R A]
variable (f : σ → A) (h : ∀ i j, Commute (f i) (f j))

theorem commute_aevalComm_aevalComm (p q : MvPolynomial σ R) :
    Commute (aevalComm f h p) (aevalComm f h q) := by sorry

-- Prove2me | Theorems.hex_7f.hex_d3.Thm_WeylAlgebra_eq_zero_of_rep_nf
-- name    : WeylAlgebra.eq_zero_of_rep_nf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:12:06.569143+00:00
-- url     : https://prove2.me/theorems/7fd3a55a-4c7b-5379-a30e-32cfd4bd70fd
-- title:
--   Weyl Algebra: eq zero of rep nf
-- statement:
--   The Weyl Algebra construction uses the eq zero of rep nf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L173-L194
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L173-L194

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}
variable [IsDomain R] [CharZero R]

theorem WeylAlgebra.eq_zero_of_rep_nf (P : MvPolynomial σ (MvPolynomial σ R)) (h : rep R σ (nf P) = 0) :
    P = 0 := by sorry

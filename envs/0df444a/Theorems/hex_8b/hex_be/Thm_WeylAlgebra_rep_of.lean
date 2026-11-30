-- Prove2me | Theorems.hex_8b.hex_be.Thm_WeylAlgebra_rep_of
-- name    : WeylAlgebra.rep_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:56:05.880123+00:00
-- url     : https://prove2.me/theorems/8bbe6dee-fa01-51ec-bf94-15e7e9fe990d
-- title:
--   Weyl Algebra: rep of
-- statement:
--   The Weyl Algebra construction uses the rep of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L217-L220
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L217-L220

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
variable (R σ)
variable {R σ}

theorem WeylAlgebra.rep_of (v : σ ⊕ σ) : rep R σ (of R v) = repGen R σ v := by sorry

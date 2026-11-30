-- Prove2me | Theorems.hex_cb.hex_f7.Thm_WeylAlgebra_nf_monomial
-- name    : WeylAlgebra.nf_monomial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:04:12.45491+00:00
-- url     : https://prove2.me/theorems/cbf78680-6585-5dde-aa9a-9a666af399d9
-- title:
--   Weyl Algebra: nf monomial
-- statement:
--   The Weyl Algebra construction uses the nf monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L49-L53
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L49-L53

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}

theorem WeylAlgebra.nf_monomial (b : σ →₀ ℕ) (c : MvPolynomial σ R) :
    nf (monomial b c) = ι R σ c * η R σ (monomial b 1) := by sorry

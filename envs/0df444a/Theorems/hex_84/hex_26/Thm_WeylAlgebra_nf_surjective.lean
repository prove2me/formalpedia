-- Prove2me | Theorems.hex_84.hex_26.Thm_WeylAlgebra_nf_surjective
-- name    : WeylAlgebra.nf_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:11:04.418008+00:00
-- url     : https://prove2.me/theorems/84266176-9805-55de-8bda-062e2457af1d
-- title:
--   Weyl Algebra: nf surjective
-- statement:
--   The Weyl Algebra construction uses the nf surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L78-L110
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L78-L110

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}

theorem WeylAlgebra.nf_surjective :
    Function.Surjective (nf : MvPolynomial σ (MvPolynomial σ R) →+ WeylAlgebra R σ) := by sorry

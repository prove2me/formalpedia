-- Prove2me | Theorems.hex_89.hex_ed.Thm_WeylAlgebra_nf_C
-- name    : WeylAlgebra.nf_C
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:04:13.912631+00:00
-- url     : https://prove2.me/theorems/89edf5f5-9a56-59b3-9e81-d2328fadd530
-- title:
--   Weyl Algebra: nf C
-- statement:
--   The Weyl Algebra construction uses the nf C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L55-L57
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L55-L57

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}

theorem WeylAlgebra.nf_C (c : MvPolynomial σ R) : nf (C c) = ι R σ c := by sorry

-- Prove2me | Theorems.hex_74.hex_4b.Thm_P2M_WeylAlgebra___mul_nf_mem_4405c71577c3
-- name    : P2M_WeylAlgebra___mul_nf_mem_4405c71577c3
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:11:15.334247+00:00
-- url     : https://prove2.me/theorems/744bd997-6429-5e2d-b9f4-a551d72fa679
-- title:
--   P2 M Weyl Algebra   mul nf mem 4405c71577c3: P2 M Weyl Algebra   mul nf mem 4405c71577c3
-- statement:
--   The P2 M Weyl Algebra   mul nf mem 4405c71577c3 construction uses the P2 M Weyl Algebra   mul nf mem 4405c71577c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L61-L65
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L61-L65

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}

theorem P2M_WeylAlgebra___mul_nf_mem_4405c71577c3 (a : MvPolynomial σ R) (P : MvPolynomial σ (MvPolynomial σ R)) :
    ι R σ a * nf P ∈ (nf : MvPolynomial σ (MvPolynomial σ R) →+ WeylAlgebra R σ).range := by sorry

alias «WeylAlgebra».«ι_mul_nf_mem» := P2M_WeylAlgebra___mul_nf_mem_4405c71577c3

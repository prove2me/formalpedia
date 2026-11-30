-- Prove2me | Theorems.hex_af.hex_25.Thm_P2M_WeylAlgebra___commute_17828e83c9ac
-- name    : P2M_WeylAlgebra___commute_17828e83c9ac
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:56:16.633496+00:00
-- url     : https://prove2.me/theorems/af254e05-e31b-5c7a-97d0-a6df4eac8f9a
-- title:
--   P2 M Weyl Algebra   commute 17828e83c9ac: P2 M Weyl Algebra   commute 17828e83c9ac
-- statement:
--   The P2 M Weyl Algebra   commute 17828e83c9ac construction uses the P2 M Weyl Algebra   commute 17828e83c9ac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L113-L114
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L113-L114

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

theorem P2M_WeylAlgebra___commute_17828e83c9ac (p q : MvPolynomial σ R) : Commute (ι R σ p) (ι R σ q) := by sorry

alias «WeylAlgebra».«ι_commute» := P2M_WeylAlgebra___commute_17828e83c9ac

-- Prove2me | Theorems.hex_b1.hex_98.Thm_WeylAlgebra_totalDegree_pderiv_le
-- name    : WeylAlgebra.totalDegree_pderiv_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:11:13.446244+00:00
-- url     : https://prove2.me/theorems/b198d371-307f-527d-b03c-8ea789279ed3
-- title:
--   Weyl Algebra: total Degree pderiv le
-- statement:
--   The Weyl Algebra construction uses the total Degree pderiv le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L135-L146
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Faithful.lean#L135-L146

module
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*}

theorem WeylAlgebra.totalDegree_pderiv_le (i : σ) {S : Type*} [CommRing S] (P : MvPolynomial σ S) {d : ℕ}
    (hP : P.totalDegree ≤ d + 1) : (pderiv i P).totalDegree ≤ d := by sorry

-- Prove2me | Theorems.hex_a8.hex_68.Thm_MohP3_good_mul_x
-- name    : MohP3.good_mul_x
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T21:56:39.840719+00:00
-- url     : https://prove2.me/theorems/a868ccf0-36b6-4a10-be98-7bd9066d649b
-- title:
--   Moh P3: good mul x
-- statement:
--   The Moh P3 construction uses the good mul x property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/moh-p3-set-theoretic-complete-intersection/blob/abbdac729c91a6c7784a3dd15ff6828f2ce6e7fc/MohP3/Kernel.lean#L83-L94
-- source:
--   https://github.com/GrgAakash/moh-p3-set-theoretic-complete-intersection/blob/abbdac729c91a6c7784a3dd15ff6828f2ce6e7fc/MohP3/Kernel.lean#L83-L94

module
public import Definitions.hex_21.hex_7c.Def_MohP3_Closure
public import Definitions.hex_d7.hex_b3.Def_MohP3_Independence
public import Definitions.hex_e5.hex_3a.Def_MohP3_Kernel
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3

theorem MohP3.good_mul_x {g : R} (h : Good g) : Good (x * g) := by sorry

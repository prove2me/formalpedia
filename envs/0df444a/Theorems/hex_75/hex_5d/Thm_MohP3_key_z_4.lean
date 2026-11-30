-- Prove2me | Theorems.hex_75.hex_5d.Thm_MohP3_key_z_4
-- name    : MohP3.key_z_4
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T21:55:07.79646+00:00
-- url     : https://prove2.me/theorems/755d8256-51a9-5670-82b7-aaa6dd1ce43d
-- title:
--   Moh P3: key z 4
-- statement:
--   The Moh P3 construction uses the key z 4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/moh-p3-set-theoretic-complete-intersection/blob/abbdac729c91a6c7784a3dd15ff6828f2ce6e7fc/MohP3/Closure.lean#L158-L163
-- source:
--   https://github.com/GrgAakash/moh-p3-set-theoretic-complete-intersection/blob/abbdac729c91a6c7784a3dd15ff6828f2ce6e7fc/MohP3/Closure.lean#L158-L163

module
public import Definitions.hex_48.hex_77.Def_MohP3_Certificate
public import Definitions.hex_21.hex_7c.Def_MohP3_Closure
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MvPolynomial
open MohP3

theorem MohP3.key_z_4 : (18 : R) * (z * hh 4) - ∑ j, iota (QZ 4 j) * hh j ∈ P := by sorry

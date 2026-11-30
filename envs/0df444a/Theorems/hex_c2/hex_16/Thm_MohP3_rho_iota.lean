-- Prove2me | Theorems.hex_c2.hex_16.Thm_MohP3_rho_iota
-- name    : MohP3.rho_iota
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T21:55:45.889737+00:00
-- url     : https://prove2.me/theorems/c216a017-fc8d-58f0-b109-66bc2f760969
-- title:
--   Moh P3: rho iota
-- statement:
--   The Moh P3 construction uses the rho iota property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/GrgAakash/moh-p3-set-theoretic-complete-intersection/blob/abbdac729c91a6c7784a3dd15ff6828f2ce6e7fc/MohP3/Kernel.lean#L33-L40
-- source:
--   https://github.com/GrgAakash/moh-p3-set-theoretic-complete-intersection/blob/abbdac729c91a6c7784a3dd15ff6828f2ce6e7fc/MohP3/Kernel.lean#L33-L40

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

theorem MohP3.rho_iota (p : Polynomial ℚ) : rho (iota p) = p.comp (Polynomial.X^8) := by sorry

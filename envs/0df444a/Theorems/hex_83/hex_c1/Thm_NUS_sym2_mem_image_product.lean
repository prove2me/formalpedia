-- Prove2me | Theorems.hex_83.hex_c1.Thm_NUS_sym2_mem_image_product
-- name    : NUS.sym2_mem_image_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:55:34.17275+00:00
-- url     : https://prove2.me/theorems/83c13544-e80c-5878-9d70-075b5127e9c7
-- title:
--   NUS: sym2 mem image product
-- statement:
--   Every `Sym2` element supported in `H` lies in the image of `H ×ˢ H`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L655-L660
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CommonCut.lean#L655-L660

import Mathlib
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
set_option autoImplicit false
open NUS
universe u
variable {V : Type*} [Fintype V] [DecidableEq V]
omit [Fintype V]

theorem NUS.sym2_mem_image_product (H : Finset V) (z : Sym2 V) (h : ∀ v ∈ z, v ∈ H) :
    z ∈ (H ×ˢ H).image (fun p : V × V => s(p.1, p.2)) := by sorry

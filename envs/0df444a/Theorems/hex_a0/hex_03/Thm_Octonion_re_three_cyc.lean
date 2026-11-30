-- Prove2me | Theorems.hex_a0.hex_03.Thm_Octonion_re_three_cyc
-- name    : Octonion.re_three_cyc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:36:05.339309+00:00
-- url     : https://prove2.me/theorems/a003bcd8-0dba-4e01-a49c-91ef2eca2dd6
-- title:
--   Octonion: re three cyc
-- statement:
--   Cyclic invariance of the real part of a triple product.  `re_mul_assoc` moves the bracket,
--   `re_mul_comm` rotates the factors.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L136-L138
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L136-L138

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.re_three_cyc (x y z : Octonion) :
    re (mul (mul x y) z) = re (mul (mul y z) x) := by sorry

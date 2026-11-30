-- Prove2me | Theorems.hex_6d.hex_48.Thm_Octonion_re_mul_comm
-- name    : Octonion.re_mul_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:37:39.676347+00:00
-- url     : https://prove2.me/theorems/6d48c341-8b15-44a1-8397-4a5201cb9fcb
-- title:
--   Octonion: re mul comm
-- statement:
--   The trace form is symmetric: the real part of a product does not see the order of the
--   factors, even though `𝕆` is not commutative.  Equivalently, `re` kills every commutator.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionTrace.lean#L59-L60
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionTrace.lean#L59-L60

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
set_option autoImplicit true
open Octonion

theorem Octonion.re_mul_comm (x y : Octonion) : re (mul x y) = re (mul y x) := by sorry

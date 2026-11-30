-- Prove2me | Theorems.hex_5a.hex_10.Thm_Octonion_re_mul_conj_comm
-- name    : Octonion.re_mul_conj_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:33:08.745392+00:00
-- url     : https://prove2.me/theorems/5a10b458-3c1a-4f57-9fd5-27ce20716f92
-- title:
--   Octonion: re mul conj comm
-- statement:
--   Symmetry of the trace form `⟨x, y⟩ = re (x ȳ)`, in the conjugated shape the Albert
--   inner product actually uses.  Derived from `conj_mul` and `conj_conj` rather than
--   recomputed.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionTrace.lean#L83-L85
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionTrace.lean#L83-L85

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
set_option autoImplicit true
open Octonion

theorem Octonion.re_mul_conj_comm (x y : Octonion) :
    re (mul x (conj y)) = re (mul y (conj x)) := by sorry

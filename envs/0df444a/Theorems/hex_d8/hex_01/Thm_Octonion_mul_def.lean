-- Prove2me | Theorems.hex_d8.hex_01.Thm_Octonion_mul_def
-- name    : Octonion.mul_def
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:24:59.019881+00:00
-- url     : https://prove2.me/theorems/d801dcc3-703b-4d8b-9926-25588648cb9a
-- title:
--   Octonion: mul def
-- statement:
--   The `Mul` instance is the explicit `Octonion.mul`.  Bridges the `*`-notation
--   statements below to the `mul`-form ones used throughout `Octonions.lean`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionTrace.lean#L55-L55
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionTrace.lean#L55-L55

import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
set_option autoImplicit true
open Octonion

theorem Octonion.mul_def (x y : Octonion) : x * y = mul x y := by sorry

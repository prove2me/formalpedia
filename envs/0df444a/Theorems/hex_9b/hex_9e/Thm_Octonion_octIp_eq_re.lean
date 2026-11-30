-- Prove2me | Theorems.hex_9b.hex_9e.Thm_Octonion_octIp_eq_re
-- name    : Octonion.octIp_eq_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:36:08.15817+00:00
-- url     : https://prove2.me/theorems/9b9e7364-229f-4e6a-a915-b7d284e5de23
-- title:
--   Octonion: oct Ip eq re
-- statement:
--   The Euclidean inner product is the trace form: `⟨x, y⟩ = re (x ȳ)`.  This is the bridge to
--   `OctonionTrace.lean`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L131-L132
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L131-L132

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.octIp_eq_re (x y : Octonion) : octIp x y = re (mul x (conj y)) := by sorry

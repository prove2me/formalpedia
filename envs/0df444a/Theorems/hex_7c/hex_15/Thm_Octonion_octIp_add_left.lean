-- Prove2me | Theorems.hex_7c.hex_15.Thm_Octonion_octIp_add_left
-- name    : Octonion.octIp_add_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:13:04.253053+00:00
-- url     : https://prove2.me/theorems/7c152641-289d-43b0-a9d6-87284ecb2c11
-- title:
--   Octonion: oct Ip add left
-- statement:
--   The Octonion construction uses the oct Ip add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L95-L98
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L95-L98

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.octIp_add_left (x y z : Octonion) :
    octIp (x + y) z = octIp x z + octIp y z := by sorry

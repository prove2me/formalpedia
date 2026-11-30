-- Prove2me | Theorems.hex_bd.hex_42.Thm_Octonion_octIp_smul_left
-- name    : Octonion.octIp_smul_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:13:07.940049+00:00
-- url     : https://prove2.me/theorems/bd426ec1-7b7f-48a7-899b-c643d3464a06
-- title:
--   Octonion: oct Ip smul left
-- statement:
--   The Octonion construction uses the oct Ip smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L100-L103
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L100-L103

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.octIp_smul_left (r : ℝ) (x y : Octonion) :
    octIp (r • x) y = r * octIp x y := by sorry

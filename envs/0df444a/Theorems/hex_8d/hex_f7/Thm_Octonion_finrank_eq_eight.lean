-- Prove2me | Theorems.hex_8d.hex_f7.Thm_Octonion_finrank_eq_eight
-- name    : Octonion.finrank_eq_eight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T04:36:03.463047+00:00
-- url     : https://prove2.me/theorems/8df7cd29-6fc5-4fc3-8e08-c9a83720eef0
-- title:
--   Octonion: finrank eq eight
-- statement:
--   The octonions are 8-dimensional over `ℝ`.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L166-L167
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/OctonionModule.lean#L166-L167

import Definitions.hex_60.hex_6f.Def_CompositionAlgebras_OctonionTrace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Definitions.hex_bc.hex_59.Def_CompositionAlgebras_OctonionModule
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.finrank_eq_eight : Module.finrank ℝ Octonion = 8 := by sorry

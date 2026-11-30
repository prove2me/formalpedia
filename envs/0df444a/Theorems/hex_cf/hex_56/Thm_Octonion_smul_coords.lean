-- Prove2me | Theorems.hex_cf.hex_56.Thm_Octonion_smul_coords
-- name    : Octonion.smul_coords
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:16:19.359173+00:00
-- url     : https://prove2.me/theorems/cf56eeaf-53ee-5ad6-af81-0f2cf60398fd
-- title:
--   Octonion: smul coords
-- statement:
--   The Octonion construction uses the smul coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L76-L76
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L76-L76

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.smul_coords (r : ℝ) (a : Octonion) (i : Fin 8) : (r • a).coords i = r * a.coords i := by sorry

attribute [defeq] Octonion.smul_coords

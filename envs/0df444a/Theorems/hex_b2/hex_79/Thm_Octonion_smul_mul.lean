-- Prove2me | Theorems.hex_b2.hex_79.Thm_Octonion_smul_mul
-- name    : Octonion.smul_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:36:57.775494+00:00
-- url     : https://prove2.me/theorems/b279e281-8dd9-4dad-90a2-d20f92dc2e78
-- title:
--   Octonion: smul mul
-- statement:
--   The Octonion construction uses the smul mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L248-L249
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L248-L249

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
set_option maxHeartbeats 800000

theorem Octonion.smul_mul (r : ℝ) (a b : Octonion) : mul (r • a) b = r • mul a b := by sorry

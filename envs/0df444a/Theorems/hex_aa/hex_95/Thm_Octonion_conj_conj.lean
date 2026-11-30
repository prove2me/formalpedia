-- Prove2me | Theorems.hex_aa.hex_95.Thm_Octonion_conj_conj
-- name    : Octonion.conj_conj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:35:25.422888+00:00
-- url     : https://prove2.me/theorems/aa95a393-4fb8-5062-b3e1-a6c76e89dba0
-- title:
--   Octonion: conj conj
-- statement:
--   Conjugation is involutive: a** = a.
--
--   Source: https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L200-L201
-- source:
--   https://github.com/ehrlich-b/composition-algebras/blob/98d4437ce1bfd8d042b8383e0cfe28ec3e595eee/CompositionAlgebras/Octonions.lean#L200-L201

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions
set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion

theorem Octonion.conj_conj (a : Octonion) : conj (conj a) = a := by sorry

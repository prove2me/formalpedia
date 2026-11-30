-- Prove2me | Theorems.hex_4d.hex_61.Thm_BN_exists_eq_succAbove_of_strictMono
-- name    : BN.exists_eq_succAbove_of_strictMono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:59:59.155205+00:00
-- url     : https://prove2.me/theorems/4d61f90f-e661-5b8c-af71-fc48dbb5e678
-- title:
--   BN: exists eq succ Above of strict Mono
-- statement:
--   The BN construction uses the exists eq succ Above of strict Mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L119-L147
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L119-L147

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
set_option autoImplicit true
open Function Matrix
open BN
variable {m n : Type*} [LinearOrder m] [LinearOrder n]

theorem BN.exists_eq_succAbove_of_strictMono {f : Fin 2 → Fin 3} (hf : StrictMono f) :
    ∃ k : Fin 3, f = Fin.succAbove k := by sorry

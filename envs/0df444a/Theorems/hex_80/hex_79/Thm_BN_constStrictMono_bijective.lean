-- Prove2me | Theorems.hex_80.hex_79.Thm_BN_constStrictMono_bijective
-- name    : BN.constStrictMono_bijective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:58.815027+00:00
-- url     : https://prove2.me/theorems/8079d4d8-5bf1-5b7c-b296-de86477f490d
-- title:
--   BN: const Strict Mono bijective
-- statement:
--   The BN construction uses the const Strict Mono bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L165-L169
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L165-L169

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

theorem BN.constStrictMono_bijective : Bijective constStrictMono := by sorry

-- Prove2me | Theorems.hex_77.hex_aa.Thm_BN_strictMono_eq_id
-- name    : BN.strictMono_eq_id
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:59:10.853597+00:00
-- url     : https://prove2.me/theorems/77aa686e-f2ca-5892-940a-e388114f9dd7
-- title:
--   BN: strict Mono eq id
-- statement:
--   The BN construction uses the strict Mono eq id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L115-L117
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Basic.lean#L115-L117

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

theorem BN.strictMono_eq_id {k : ℕ} {f : Fin k → Fin k} (hf : StrictMono f) : f = id := by sorry

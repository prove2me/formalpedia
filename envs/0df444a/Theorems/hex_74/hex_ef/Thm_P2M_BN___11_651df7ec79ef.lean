-- Prove2me | Theorems.hex_74.hex_ef.Thm_P2M_BN___11_651df7ec79ef
-- name    : P2M_BN___11_651df7ec79ef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:46:50.121215+00:00
-- url     : https://prove2.me/theorems/74ef36c4-a57c-5ee0-959a-316163bb036d
-- title:
--   P2 M BN   11 651df7ec79ef: P2 M BN   11 651df7ec79ef
-- statement:
--   The P2 M BN   11 651df7ec79ef construction uses the P2 M BN   11 651df7ec79ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L120-L135
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Data.lean#L120-L135

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)

theorem P2M_BN___11_651df7ec79ef : 𝒜 t q 1 1 = 1 + 2 * m t q 2 := by sorry

alias «BN».«𝒜_11» := P2M_BN___11_651df7ec79ef

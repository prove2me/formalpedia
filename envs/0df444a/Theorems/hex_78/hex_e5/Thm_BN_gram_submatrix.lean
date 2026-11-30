-- Prove2me | Theorems.hex_78.hex_e5.Thm_BN_gram_submatrix
-- name    : BN.gram_submatrix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:05:48.851819+00:00
-- url     : https://prove2.me/theorems/78e5aa2d-aa7e-5f97-8d9f-6306d5c3526c
-- title:
--   BN: gram submatrix
-- statement:
--   The BN construction uses the gram submatrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L310-L313
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L310-L313

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
import Theorems.hex_b3.hex_5d.Thm_BN_IsCompletelyPositive_submatrix

set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.gram_submatrix {ι : Type*} (z : n → Fin 2 → ℝ) (e : ι → n) :
    (gram z).submatrix e e = gram (z ∘ e) := by sorry

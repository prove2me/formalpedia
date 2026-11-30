-- Prove2me | Theorems.hex_8a.hex_bb.Thm_BN_isCompletelyPositive_M_Xconfig_sorted
-- name    : BN.isCompletelyPositive_M_Xconfig_sorted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:27:36.583736+00:00
-- url     : https://prove2.me/theorems/8abbab19-dfdb-5eb8-b1f6-71490772aa5f
-- title:
--   BN: is Completely Positive M Xconfig sorted
-- statement:
--   The BN construction uses the is Completely Positive M Xconfig sorted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L846-L873
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/HalfPlane.lean#L846-L873

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Mathlib.Data.Fin.Tuple.Sort
import Definitions.hex_98.hex_5d.Def_BN_M_HalfPlane
set_option autoImplicit true
open Matrix Filter
open scoped Matrix Topology
open BN
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
set_option linter.unusedSectionVars false
noncomputable section
set_option maxHeartbeats 400000

theorem BN.isCompletelyPositive_M_Xconfig_sorted {k p : ℕ} [NeZero k]
    (s t : Fin k → ℝ) (ρ x : Fin p → ℝ) (hs : ∀ i, 0 < s i)
    (ht : ∀ i, 0 < t i) (hρ : ∀ j, 0 < ρ j) (hx : ∀ j, 0 ≤ x j) :
    IsCompletelyPositive (M (Xconfig s t ρ x)) := by sorry

-- Prove2me | Theorems.hex_7d.hex_25.Thm_BN_MX_z0_z0_pos
-- name    : BN.MX_z0_z0_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:46:44.380827+00:00
-- url     : https://prove2.me/theorems/7d253318-b6dc-5c52-aeac-b5e6021b5a86
-- title:
--   BN: MX z0 z0 pos
-- statement:
--   The BN construction uses the MX z0 z0 pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L520-L523
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L520-L523

import Definitions.hex_32.hex_95.Def_BN_M_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Definitions.hex_48.hex_02.Def_BN_M_Config
set_option autoImplicit true
open BN
open Matrix Finset Function
open scoped Matrix
noncomputable section
variable {k p : ℕ}
variable (s t : Fin k → ℝ) (ρ x : Fin p → ℝ)

theorem BN.MX_z0_z0_pos (hs : ∀ i, 0 < s i) (hx : ∀ j, 0 ≤ x j) :
    0 < M (Xconfig s t ρ x) idxZ0 idxZ0 := by sorry

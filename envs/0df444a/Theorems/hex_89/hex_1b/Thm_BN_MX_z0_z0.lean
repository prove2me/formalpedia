-- Prove2me | Theorems.hex_89.hex_1b.Thm_BN_MX_z0_z0
-- name    : BN.MX_z0_z0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:21:24.387362+00:00
-- url     : https://prove2.me/theorems/891bce96-f78b-5f42-bafe-dcf834b4bdec
-- title:
--   BN: MX z0 z0
-- statement:
--   `M_{00} = 1 + σ`.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L336-L373
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Config.lean#L336-L373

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

theorem BN.MX_z0_z0 (hs : ∀ i, 0 < s i) (hx : ∀ j, 0 ≤ x j) :
    M (Xconfig s t ρ x) idxZ0 idxZ0 = 1 + configσ s := by sorry

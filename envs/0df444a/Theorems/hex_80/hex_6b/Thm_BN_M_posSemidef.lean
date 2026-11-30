-- Prove2me | Theorems.hex_80.hex_6b.Thm_BN_M_posSemidef
-- name    : BN.M_posSemidef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:18:04.64676+00:00
-- url     : https://prove2.me/theorems/806b7141-899e-55e3-b26e-73776e056bad
-- title:
--   BN: M pos Semidef
-- statement:
--   The BN construction uses the M pos Semidef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L133-L137
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/Basic.lean#L133-L137

import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Lattice
import Definitions.hex_32.hex_95.Def_BN_M_Basic
set_option autoImplicit true
open BN
open Matrix Finset
open scoped Matrix
variable {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
noncomputable section

theorem BN.M_posSemidef {X : Matrix n n ℝ} (hX : X.PosSemidef) : (M X).PosSemidef := by sorry

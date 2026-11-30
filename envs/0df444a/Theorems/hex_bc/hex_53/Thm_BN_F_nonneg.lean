-- Prove2me | Theorems.hex_bc.hex_53.Thm_BN_F_nonneg
-- name    : BN.F_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:22.875857+00:00
-- url     : https://prove2.me/theorems/bc53e65e-46f7-40f3-b800-b7817711fddd
-- title:
--   BN: F nonneg
-- statement:
--   The BN construction uses the F nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Spectrum.lean#L62-L64
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Basic/Spectrum.lean#L62-L64

import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
set_option autoImplicit true
open BN
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {A : Matrix n n ℝ}

theorem BN.F_nonneg (hA : A.IsHermitian) : 0 ≤ F hA := by sorry

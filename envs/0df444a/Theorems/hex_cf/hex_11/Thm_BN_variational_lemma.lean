-- Prove2me | Theorems.hex_cf.hex_11.Thm_BN_variational_lemma
-- name    : BN.variational_lemma
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:19:10.742579+00:00
-- url     : https://prove2.me/theorems/cf11f27c-edb5-531f-a5ed-59f4b3e23255
-- title:
--   BN: variational lemma
-- statement:
--   The BN construction uses the variational lemma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean#L412-L475
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean#L412-L475

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Definitions.hex_1d.hex_37.Def_BN_Basic_Inner
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Rank
import Definitions.hex_d0.hex_b3.Def_BN_Spectral_Variational
set_option autoImplicit true
open BN
open Matrix Finset
open scoped InnerProductSpace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}
set_option linter.unusedSectionVars false
noncomputable section

theorem BN.variational_lemma (hB : B.IsHermitian) {X : Matrix n n ℝ}
    (hX : X.PosSemidef) (hr : X.rank ≤ 2) :
    inner B X ≤ Real.sqrt (F hB) * Real.sqrt (inner X X) := by sorry

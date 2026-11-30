-- Prove2me | Theorems.hex_54.hex_f0.Thm_BN_eigenvalues_le_lambdaMax
-- name    : BN.eigenvalues_le_lambdaMax
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:43.149133+00:00
-- url     : https://prove2.me/theorems/54f0ac93-0c52-54cf-83f3-d735cd6b48a3
-- title:
--   BN: eigenvalues le lambda Max
-- statement:
--   The BN construction uses the eigenvalues le lambda Max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean#L84-L89
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean#L84-L89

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

theorem BN.eigenvalues_le_lambdaMax [Nonempty n] (hB : B.IsHermitian) (i : n) :
    hB.eigenvalues i ≤ lambdaMax hB := by sorry

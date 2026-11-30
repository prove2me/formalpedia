-- Prove2me | Theorems.hex_82.hex_20.Thm_BN_dotProduct_mulVec_le_abs
-- name    : BN.dotProduct_mulVec_le_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:35.402136+00:00
-- url     : https://prove2.me/theorems/8220bbbc-0c1f-43cc-8276-b4c6addd8d8a
-- title:
--   BN: dot Product mul Vec le abs
-- statement:
--   **SP01.** Replacing a vector by its absolute value cannot decrease the Rayleigh
--   form of an entrywise nonnegative matrix.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L70-L79
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Perron.lean#L70-L79

import Definitions.hex_ec.hex_6f.Def_BN_Basic_Spectrum
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_50.hex_da.Def_BN_Spectral_Perron
set_option autoImplicit true
open BN
open Matrix Module.End Metric WithLp
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
variable {n : Type*} [Fintype n] [DecidableEq n]
variable {B : Matrix n n ℝ}

theorem BN.dotProduct_mulVec_le_abs (hnn : ∀ i j, 0 ≤ B i j) (x : n → ℝ) :
    x ⬝ᵥ B *ᵥ x ≤ |x| ⬝ᵥ B *ᵥ |x| := by sorry

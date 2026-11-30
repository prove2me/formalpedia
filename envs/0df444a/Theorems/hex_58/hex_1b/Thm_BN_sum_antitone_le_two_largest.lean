-- Prove2me | Theorems.hex_58.hex_1b.Thm_BN_sum_antitone_le_two_largest
-- name    : BN.sum_antitone_le_two_largest
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:53:40.127422+00:00
-- url     : https://prove2.me/theorems/581b5586-6cc4-5324-b34d-fce2300eaf24
-- title:
--   BN: sum antitone le two largest
-- statement:
--   The BN construction uses the sum antitone le two largest property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean#L242-L285
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Spectral/Variational.lean#L242-L285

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

theorem BN.sum_antitone_le_two_largest {m : ℕ} (hm : 2 ≤ m)
    (lam q : Fin m → ℝ) (hlam : Antitone lam)
    (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) (hsum : ∑ i, q i = 2) :
    ∑ i, lam i * q i ≤ lam ⟨0, by omega⟩ + lam ⟨1, by omega⟩ := by sorry

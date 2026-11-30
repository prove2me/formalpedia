-- Prove2me | Theorems.hex_b0.hex_47.Thm_OAI_SevenEighths_InverseMoment_weighted_cauchy_fiber
-- name    : OAI.SevenEighths.InverseMoment.weighted_cauchy_fiber
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T23:00:23.266752+00:00
-- url     : https://prove2.me/theorems/b047849c-0cd4-48e2-81e1-2ed098178f5d
-- title:
--   Inverse Moment: weighted cauchy fiber
-- statement:
--   The Inverse Moment construction uses the weighted cauchy fiber property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Descent/Fibers.lean#L78-L89
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Descent/Fibers.lean#L78-L89

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_52.Def_OAI_NumberTheory_DirichletL_Descent_Fibers
set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.InverseMoment
open scoped BigOperators
noncomputable section

theorem OAI.SevenEighths.InverseMoment.weighted_cauchy_fiber {ι κ : Type*} [DecidableEq κ]
    (s : Finset ι) (t : Finset κ) (p : ι → κ) (w : ι → ℝ)
    (D : κ → ℝ) (f g : κ → ℂ) (hp : ∀ i ∈ s, p i ∈ t)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hD : ∀ j ∈ t, ∑ i ∈ s with p i = j, w i ≤ D j) :
    ‖∑ i ∈ s, (w i : ℂ) * f (p i) * star (g (p i))‖ ≤
      Real.sqrt (weightedEnergy t D f) * Real.sqrt (weightedEnergy t D g) := by sorry

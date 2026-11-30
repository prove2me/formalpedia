-- Prove2me | Theorems.hex_6e.hex_24.Thm_OAI_SevenEighths_CenteredMomentCorrelation_localCorrelation_units
-- name    : OAI.SevenEighths.CenteredMomentCorrelation.localCorrelation_units
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T19:44:22.452341+00:00
-- url     : https://prove2.me/theorems/6e243dda-e3ab-4137-bf71-687a39867c65
-- title:
--   Centered Moment Correlation: local Correlation units
-- statement:
--   The Centered Moment Correlation construction uses the local Correlation units property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Moments/Correlation.lean#L148-L158
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Moments/Correlation.lean#L148-L158

import Mathlib.NumberTheory.JacobiSum.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.GroupTheory.Index
import Definitions.hex_82.hex_62.Def_OAI_NumberTheory_DirichletL_Moments_Correlation
set_option autoImplicit false
open OAI
open scoped BigOperators Classical
open OAI.SevenEighths OAI.SevenEighths.CenteredMomentCorrelation
noncomputable section
variable {R X Y : Type*} [CommRing R] [Fintype R] [Fintype X] [Fintype Y]
variable {F : Type*} [Field F] [Fintype F]

theorem OAI.SevenEighths.CenteredMomentCorrelation.localCorrelation_units (χ : MulChar F ℂ) {n₁ n₂ : F}
    (h₁ : n₁ ≠ 0) (h₂ : n₂ ≠ 0) (k : F) :
    localCorrelation χ n₁ n₂ k = χ (n₁ / n₂) *
      (if k = 0 then (Fintype.card F : ℂ) - 1
       else if χ = 1 then (Fintype.card F : ℂ) - 2 else -1) := by sorry

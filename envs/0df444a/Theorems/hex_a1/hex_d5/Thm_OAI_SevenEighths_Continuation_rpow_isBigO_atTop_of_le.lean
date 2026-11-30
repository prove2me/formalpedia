-- Prove2me | Theorems.hex_a1.hex_d5.Thm_OAI_SevenEighths_Continuation_rpow_isBigO_atTop_of_le
-- name    : OAI.SevenEighths.Continuation.rpow_isBigO_atTop_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:15:55.1362+00:00
-- url     : https://prove2.me/theorems/a1d515cd-1131-4b73-83ed-ed44a1f318f7
-- title:
--   Continuation: rpow is Big O at Top of le
-- statement:
--   The Continuation construction uses the rpow is Big O at Top of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Continuation.lean#L21-L27
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Continuation.lean#L21-L27

import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Definitions.hex_7a.hex_81.Def_OAI_NumberTheory_DirichletL_Supremum
import Definitions.hex_74.hex_c7.Def_OAI_NumberTheory_DirichletL_Continuation
set_option autoImplicit false
open OAI
noncomputable section
open Filter Asymptotics MeasureTheory
open scoped Topology
open OAI.SevenEighths OAI.SevenEighths.Continuation

theorem OAI.SevenEighths.Continuation.rpow_isBigO_atTop_of_le {a b : ℝ} (h : a ≤ b) :
    (fun x : ℝ => x ^ a) =O[atTop] (fun x : ℝ => x ^ b) := by sorry

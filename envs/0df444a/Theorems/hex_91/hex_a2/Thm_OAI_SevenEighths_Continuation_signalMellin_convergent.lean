-- Prove2me | Theorems.hex_91.hex_a2.Thm_OAI_SevenEighths_Continuation_signalMellin_convergent
-- name    : OAI.SevenEighths.Continuation.signalMellin_convergent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T22:44:40.813485+00:00
-- url     : https://prove2.me/theorems/91a278c4-1821-429a-bf72-636bb9500777
-- title:
--   Continuation: signal Mellin convergent
-- statement:
--   The Continuation construction uses the signal Mellin convergent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Continuation.lean#L46-L57
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Continuation.lean#L46-L57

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

theorem OAI.SevenEighths.Continuation.signalMellin_convergent (f : ℝ → ℂ) (a c : ℝ)
    (hlocal : LocallyIntegrableOn f (Set.Ioi 0))
    (htop : f =O[atTop] (fun x : ℝ => x ^ (a + c)))
    (hzero : RapidDecayAtZero f) {s : ℂ} (hs : a < s.re) :
    MellinConvergent f (-(s + (c : ℂ))) := by sorry

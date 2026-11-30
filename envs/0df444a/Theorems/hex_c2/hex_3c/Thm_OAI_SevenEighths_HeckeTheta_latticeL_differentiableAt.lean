-- Prove2me | Theorems.hex_c2.hex_3c.Thm_OAI_SevenEighths_HeckeTheta_latticeL_differentiableAt
-- name    : OAI.SevenEighths.HeckeTheta.latticeL_differentiableAt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T19:53:33.476194+00:00
-- url     : https://prove2.me/theorems/c23cd067-a37c-4f85-8358-5ec189075970
-- title:
--   Hecke Theta: lattice L differentiable At
-- statement:
--   The Hecke Theta construction uses the lattice L differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Hecke/Theta.lean#L172-L181
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Hecke/Theta.lean#L172-L181

import Definitions.hex_fc.hex_83.Def_OAI_NumberTheory_DirichletL_EisensteinTheta
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Definitions.hex_f5.hex_4e.Def_OAI_NumberTheory_DirichletL_Hecke_Theta
set_option autoImplicit false
open OAI
noncomputable section
open Filter Asymptotics Set MeasureTheory
open scoped Topology BigOperators
open OAI.SevenEighths OAI.SevenEighths.HeckeTheta
open EisensteinTheta

theorem OAI.SevenEighths.HeckeTheta.latticeL_differentiableAt {N : ℕ} [NeZero N] (w : Fin N × Fin N → ℂ)
    {s : ℂ} (hs₀ : s ≠ 0) (hs₁ : s ≠ 1 ∨ ∑ a, w a = 0) :
    DifferentiableAt ℂ (latticeL w) s := by sorry

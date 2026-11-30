-- Prove2me | Theorems.hex_66.hex_ed.Thm_FourierJacobi_Measure_shellCollisionDepth_measurableSet
-- name    : FourierJacobi.Measure.shellCollisionDepth_measurableSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:49:22.885971+00:00
-- url     : https://prove2.me/theorems/66ede601-76bb-410c-999e-11e24840a111
-- title:
--   Measure: shell Collision Depth measurable Set
-- statement:
--   The Measure construction uses the shell Collision Depth measurable Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Measure/ShellCollision.lean#L86-L89
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Measure/ShellCollision.lean#L86-L89

import Definitions.hex_83.hex_44.Def_FourierJacobi_Measure_IntegerShells
import Definitions.hex_f6.hex_ad.Def_FourierJacobi_Measure_ShellCollision
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel FourierJacobi.Valuations
open FourierJacobi FourierJacobi.Measure
variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
attribute [local instance] FourierJacobi.Measure.shellCollision_t2Space
variable [MeasurableSpace K] [BorelSpace K]

theorem FourierJacobi.Measure.shellCollisionDepth_measurableSet (a : K) (n : ℤ) (c : ℕ) :
    MeasurableSet (shellCollisionDepth K a n c) := by sorry

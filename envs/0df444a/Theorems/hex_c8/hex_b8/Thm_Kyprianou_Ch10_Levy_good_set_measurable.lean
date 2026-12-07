-- Prove2me | Theorems.hex_c8.hex_b8.Thm_Kyprianou_Ch10_Levy_good_set_measurable
-- name    : Kyprianou.Ch10.Levy.good_set_measurable
-- status  : Open
-- author  : @pageman
-- created : 2026-12-07T02:49:38.99048+00:00
-- url     : https://prove2.me/theorems/c8b8de6b-1bcb-55d6-aa0f-81ff16bcdb05
-- title:
--   Measurability and full measure of the cadlag good set of a Levy process
-- statement:
--   For a Levy process $X$ on a probability space, the set $G$ of sample points whose path $t \mapsto X_t(\omega)$ is cadlag is measurable and has probability $1$. The full-measure part is the cadlag-a.e. axiom of a Levy process; the measurability of $G$ is the substantive content. This is the good-set lemma of the all-omega repackaging step of the Levy-Khintchine existence theorem for spectrally positive Levy processes in Kyprianou Chapter 10.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md section 2, Block C), Levy-Khintchine existence.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.Levy.good_set_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ≥0 → Ω → ℝ} (hX : ProbabilityTheory.IsLevyProcess X P) :
    MeasurableSet {ω | ProbabilityTheory.IsCadlag (fun t => X t ω)} ∧
      P {ω | ProbabilityTheory.IsCadlag (fun t => X t ω)} = 1 := by
  sorry

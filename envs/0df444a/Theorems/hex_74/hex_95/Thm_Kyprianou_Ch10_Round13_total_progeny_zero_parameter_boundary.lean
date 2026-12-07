-- Prove2me | Theorems.hex_74.hex_95.Thm_Kyprianou_Ch10_Round13_total_progeny_zero_parameter_boundary
-- name    : Kyprianou.Ch10.Round13.total_progeny_zero_parameter_boundary
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T20:48:51.611482+00:00
-- url     : https://prove2.me/theorems/74951d4c-ba79-541f-9e3a-09ac2707a208
-- title:
--   At zero transform parameter the total-progeny transform is the probability of finite total progeny
-- statement:
--   At the zero transform parameter the repaired total-progeny transform of Corollary 10.9 is the probability of finite total progeny: the extended exponential kernel at zero is the indicator of finite progeny, and the integral of that indicator is the measure of the finite-progeny event. This is the zero-parameter boundary of the obligation, and it is where the extinction probability of Theorem 10.5 enters. The measurability of the total progeny in the underlying variable is carried as an explicit hypothesis, because CSBPRaw gives measurability of each fixed time coordinate only and the path integral is not measurable without it.
-- source:
--   Kyprianou (2006), Chapter 10; campaign round thirteen audit of the three repair obligations

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Round13.total_progeny_zero_parameter_boundary :
    ∀ {Ω : Type} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω) (x : Kyprianou.Ch10.Time),
      Measurable (fun ω : Ω => Kyprianou.Ch10.Progeny.total Y.process ω) →
      (∫⁻ w, Kyprianou.Ch10.StageD.extendedProgenyLaplace 0
          (Kyprianou.Ch10.Progeny.total Y.process w) ∂ Y.law x) =
        (Y.law x) {ω | Kyprianou.Ch10.Progeny.total Y.process ω < (⊤ : Kyprianou.Ch10.Mass)}:= by
  sorry

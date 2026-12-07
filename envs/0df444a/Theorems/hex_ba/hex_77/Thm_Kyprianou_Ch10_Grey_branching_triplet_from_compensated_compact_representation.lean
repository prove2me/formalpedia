-- Prove2me | Theorems.hex_ba.hex_77.Thm_Kyprianou_Ch10_Grey_branching_triplet_from_compensated_compact_representation
-- name    : Kyprianou.Ch10.Grey.branching_triplet_from_compensated_compact_representation
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T23:40:16.84108+00:00
-- url     : https://prove2.me/theorems/ba77b644-1383-5aab-b6bf-53f53d5f18bd
-- title:
--   The compensated compact representation gives the textbook killed Lévy–Khintchine triplet
-- statement:
--   Take the zero atom as Gaussian variance, reweight the positive finite part into the jump measure, and adjust the drift for the textbook truncation.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.Grey.branching_triplet_from_compensated_compact_representation
    (μ : Measure Mass) [IsFiniteMeasure μ] (hInf : μ {⊤} = 0)
    (ψ : Time → ℝ) (h0 : ψ 0 ≤ 0)
    (hrep : ∀ q : Time, 0 < q →
      (∫ z, (if z = 0 then (q:ℝ)*((q:ℝ)-1)/2 else if z = ⊤ then (q:ℝ)-1 else
        (Real.exp (-((q:ℝ)*z.toReal)) - 1 + (q:ℝ)*(1-Real.exp (-z.toReal))) /
          (1-Real.exp (-z.toReal))^2) ∂μ) =
      ψ q - ψ 0 + (q:ℝ)*(ψ 0 - ψ 1)) :
    ∃ T : Mechanism.Parameters, Mechanism.psi T = ψ := by sorry

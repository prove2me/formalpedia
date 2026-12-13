-- Prove2me | Theorems.hex_5f.hex_82.Thm_RefractedLevy2010_Bridges_levyCutoffTestTail
-- name    : RefractedLevy2010.Bridges.levyCutoffTestTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:56:46.870561+00:00
-- url     : https://prove2.me/theorems/5f821e45-f578-5077-b883-26159ad959a5
-- title:
--   Small-shell finite-band L2 norms vanish uniformly in both cutoff indices
-- statement:
--   Small-shell finite-band L2 norms vanish uniformly in both cutoff indices.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_75.hex_45.Def_LeanLevy_RandomMeasure_TimeSpacePoisson

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

theorem RefractedLevy2010.Bridges.levyCutoffTestTail (ν : Measure ℝ) [SigmaFinite ν] (hν : IsLevyMeasure ν) (T : ℝ≥0) :
    let m := (volume : Measure ℝ).prod ν
    let Cut (n : ℕ) := Ioo (-1:ℝ) 1 ∩ {z : ℝ | ((n:ℝ)+1)⁻¹ ≤ |z|}
    let F (n : ℕ) := (Ioc (0:ℝ) (T:ℝ) ×ˢ Cut n).indicator (fun z : ℝ × ℝ => z.2)
    let Rem (n : ℕ) := ∫⁻ z in Ioo (-1:ℝ) 1 ∩ {z : ℝ | |z| < ((n:ℝ)+1)⁻¹},
        ENNReal.ofReal (z^2) ∂ν
    Tendsto Rem atTop (𝓝 0) ∧
    ∀ n k : ℕ, n ≤ k →
      (eLpNorm (fun z => F k z-F n z) 2 m)^2 ≤ ENNReal.ofReal (T:ℝ)*Rem n  := by sorry

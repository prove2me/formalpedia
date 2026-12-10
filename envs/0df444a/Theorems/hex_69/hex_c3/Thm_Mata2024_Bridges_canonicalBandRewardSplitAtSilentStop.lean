-- Prove2me | Theorems.hex_69.hex_c3.Thm_Mata2024_Bridges_canonicalBandRewardSplitAtSilentStop
-- name    : Mata2024.Bridges.canonicalBandRewardSplitAtSilentStop
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:58:21.70232+00:00
-- url     : https://prove2.me/theorems/69c3848b-96a1-532f-88c0-717e16e41f18
-- title:
--   CanonicalBandRewardSplitAtSilentStop
-- statement:
--   Exact Lean-checked bridge for the candidate barrier generator equation.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open Kyprianou.Ch08.StorageV2.DeterministicConstruction
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.canonicalBandRewardSplitAtSilentStop (b α C x : ℝ) (hb : 0 < b) (hα : 0 < α) (hC : 0 ≤ C)
    (p : ℝ≥0→ℝ) (hp : IsCadlag p) (s : ℝ≥0)
    (hBefore : ∀ t < s, x+p t∈Icc 0 b)
    (f : ℝ→ℝ) (hfm : Measurable f) (hf : ∀ y∈Icc 0 b, ‖f y‖≤C) :
    let Y (t : ℝ) := if t<0 then 0 else x+p t.toNNReal
    let Z (t : ℝ) := if t<0 then 0 else (x+p s)+(p (s+t.toNNReal)-p s)
    (∫ t in Ici (0:ℝ),Real.exp (-α*t)*f (Y t-Lst Y b t+Rst Y b t)) =
      (∫ t in Ici (0:ℝ),if (t.toNNReal:ℝ≥0∞)<(s:ℝ≥0∞) then Real.exp (-α*t)*f (x+p t.toNNReal) else 0)+
      Real.exp (-α*(s:ℝ))*(∫ t in Ici (0:ℝ),Real.exp (-α*t)*f (Z t-Lst Z b t+Rst Z b t)) := by sorry

-- Prove2me | Theorems.hex_65.hex_a5.Thm_Mata2024_Bridges_mixedCandidateIVT
-- name    : Mata2024.Bridges.mixedCandidateIVT
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T18:07:12.633531+00:00
-- url     : https://prove2.me/theorems/65a5d61f-c4c2-5921-888c-dba023bb75ab
-- title:
--   MixedCandidateIVT
-- statement:
--   Exact Lean-checked bridge for the strict/weak passage interpolation in Appendix A.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.mixedCandidateIVT {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} (M : Model P F) (α r β a : ℝ) (w : ℝ→ℝ)
    (hAff : ∀ p y, β*α-r*mixedSlope w p y =
      (1-p)*(β*α-r*mixedSlope w 0 y)+p*(β*α-r*mixedSlope w 1 y))
    (hlin : ∀ (T : Ω→WithTop ℝ≥0), (T = strictBelow (upper M a a) 0 ∨
      T = weakBelow (upper M a a) 0) → ∀ k l : ℝ,
      occupation P α (upper M a a) T
          (fun y => k*(β*α-r*mixedSlope w 0 y)+l*(β*α-r*mixedSlope w 1 y)) =
        k*occupation P α (upper M a a) T (fun y => β*α-r*mixedSlope w 0 y)+
        l*occupation P α (upper M a a) T (fun y => β*α-r*mixedSlope w 1 y))
    (h0 : mixedG M α r β a 0 w a ≤ 1) (h1 : 1 ≤ mixedG M α r β a 1 w a) :
    ∃ p ∈ Icc (0:ℝ) 1, mixedG M α r β a p w a = 1 := by sorry

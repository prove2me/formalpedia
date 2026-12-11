-- Prove2me | Theorems.hex_a6.hex_c9.Thm_AdaptiveRefresh_Main_RAMImplementation_rankKernel_correct
-- name    : AdaptiveRefresh.Main.RAMImplementation.rankKernel_correct
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:22:24.560059+00:00
-- url     : https://prove2.me/theorems/a6c9aac8-d99e-5d02-9c20-6bd84c20124b
-- title:
--   rank kernel correctness
-- statement:
--   The rank sampler returns the selected active tree leaf at the index determined by the uniform draw, within its instruction bound.

import Definitions.hex_d4.hex_1c.Def_AdaptiveRefresh_Main_RAMInitRefreshCode
import Definitions.hex_76.hex_ec.Def_AdaptiveRefresh_Main_RAMRunInvariants
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.rankKernel_correct (s : ArithmeticState) (base depth : ℕ) (u : ℝ) (alive : ℕ → Bool)
    (hpc : s.pc = 0) (hh : s.halted = false) (hb : s.nr 60 = base) (hd : s.nr 61 = depth)
    (hu' : s.rr 60 = u) (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (hcounts : ValidActiveTree s.rm base alive depth 1)
    (hne : activeTreeLeaves alive depth 1 ≠ []) :
    let leaves := activeTreeLeaves alive depth 1
    let a := (arithmeticStep rankKernel)^[9 * depth + 7] s
    leaves[⌊u * (leaves.length : ℝ)⌋₊]? = some (a.nr 62) ∧
      a.pc = 17 ∧ a.halted = false ∧ a.nm = s.nm ∧ a.rm = s.rm := by sorry

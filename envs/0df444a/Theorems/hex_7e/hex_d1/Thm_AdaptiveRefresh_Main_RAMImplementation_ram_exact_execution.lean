-- Prove2me | Theorems.hex_7e.hex_d1.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_exact_execution
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_exact_execution
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T21:10:25.955255+00:00
-- url     : https://prove2.me/theorems/7ed13fad-58fa-5737-9918-69430ff9d3da
-- title:
--   Exact branch of the adaptive-refresh RAM program
-- statement:
--   When the input has at most one edge per vertex on average or the sampling rate clips to one, every tape produces a successful execution for any output predicate that accepts an exact copy of the live graph.

import Definitions.hex_6c.hex_02.Def_AdaptiveRefresh_Main_RAMExecutionBounds
open MeasureTheory AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_exact_execution (K n m T : ℕ) (η c : ℝ) (G : Graph) (S : Strategy) (ω : ℕ → ℝ)
    (hK : 1 ≤ K) (hg : ValidGraph n G) (hm : G.length ≤ m)
    (hw : ∀ e ∈ G, e.weight = 1) (hp : 0 < η) (hs : η < 1/2)
    (hex : G.length ≤ n ∨ budgetSamplingRate K m η (initialMaxDegree n G) = 1)
    (Q : Graph → Graph → Prop) (hQ : ∀ live H, H.Perm live → Q live H) :
    Successful (sampledRefreshProgram K) (sampledTransferBounds K c) n m 0 T η G true S Q ω := by sorry

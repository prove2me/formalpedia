-- Prove2me | Theorems.hex_4b.hex_10.Thm_AdaptiveRefresh_Main_RAMImplementation_ram_max_degree_scan
-- name    : AdaptiveRefresh.Main.RAMImplementation.ram_max_degree_scan
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-11T22:00:09.158872+00:00
-- url     : https://prove2.me/theorems/4b1018f1-1289-589b-beee-f126862089ce
-- title:
--   Computing the maximum input degree in RAM
-- statement:
--   The degree kernel counts endpoint incidences, scans the resulting degree table and returns its maximum with a linear instruction bound.

import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode
import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh
open VehicleRoutingSurvey.Routing AdaptiveRefresh.Main AdaptiveRefresh.Main.RAMImplementation

theorem AdaptiveRefresh.Main.RAMImplementation.ram_max_degree_scan (n scratchBase edgeUBase edgeVBase : ℕ) (G : Graph)
    (hG : ValidGraph n G)
    (hU_lt : ∀ j < G.length, edgeUBase + j < scratchBase)
    (hV_lt : ∀ j < G.length, edgeVBase + j < scratchBase)
    (s : ArithmeticState) (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h18 : s.nr 18 = scratchBase) (h100 : s.nr 100 = n)
    (h108 : s.nr 108 = edgeUBase) (h109 : s.nr 109 = edgeVBase) (h112 : s.nr 112 = G.length)
    (htab : ∀ i (hi : i < G.length), s.nm (edgeUBase + i) = G[i].u ∧ s.nm (edgeVBase + i) = G[i].v) :
    ∃ steps ≤ 12 * n + 15 * G.length + 8,
      let a := (arithmeticStep maxDegKernel)^[steps] s
      a.pc = 32 ∧ a.halted = false ∧
      a.nr 15 = ((List.range n).map (fun u => (incident G u).length)).foldl max 0 ∧
      (∀ r, r < 13 ∨ 18 ≤ r → a.nr r = s.nr r) ∧
      (∀ addr, addr < scratchBase → a.nm addr = s.nm addr) ∧
      a.rr = s.rr ∧ a.rm = s.rm := by sorry

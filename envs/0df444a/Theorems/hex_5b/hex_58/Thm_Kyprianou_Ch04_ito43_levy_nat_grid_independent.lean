-- Prove2me | Theorems.hex_5b.hex_58.Thm_Kyprianou_Ch04_ito43_levy_nat_grid_independent
-- name    : Kyprianou.Ch04.ito43_levy_nat_grid_independent
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T21:57:22.054257+00:00
-- url     : https://prove2.me/theorems/5b5832b9-6f3e-4faa-bf37-f266831f9cf9
-- title:
--   Lévy increments along a monotone natural-index grid are mutually independent
-- statement:
--   Each finite set of indices embeds into a sufficiently long finite grid, whose increments are independent by the Lévy hypothesis. Apply the finite restriction characterisation of independent families.
-- source:
--   Kyprianou (2006), Chapter 4, Theorem 4.3.

import Mathlib
import Definitions.hex_b1.hex_ec.Def_Kyprianou_Ch02_LargeJumpProcess
import Definitions.hex_fe.hex_7b.Def_Kyprianou_Ch02_CompensatedSmallJumpBand
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_2f.hex_cb.Def_Kyprianou_Ch04_StochasticIntegralUCPV2
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch04
open scoped Topology
open Set

theorem Kyprianou.Ch04.ito43_levy_nat_grid_independent {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (hX : IsLevyProcess X P)
    (u : ℕ → NNReal) (hu : Monotone u) :
    iIndepFun (fun k : ℕ => fun w => X (u (k+1)) w-X (u k) w) P := by sorry

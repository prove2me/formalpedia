-- Prove2me | Theorems.hex_aa.hex_46.Thm_IsCadlag_stoppedProcess
-- name    : IsCadlag.stoppedProcess
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:25:47.525546+00:00
-- url     : https://prove2.me/theorems/aa466542-63a6-479d-a949-91fd6b6d7ba4
-- title:
--   Is Cadlag: stopped Process
-- statement:
--   If a trajectory of a process is càdlàg, then the corresponding trajectory of the stopped
--   process is also càdlàg.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StoppedProcess.lean#L104-L118

import Definitions.hex_bc.hex_c3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F001
import Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.Probability.Process.Stopping



open MeasureTheory Filter
open scoped ENNReal Topology

open MeasureTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Nonempty ι]
  {τ : Ω → WithTop ι} {ω : Ω} {t : ι} {X Y : ι → Ω → E}



variable [LinearOrder ι]



variable [TopologicalSpace ι] [OrderTopology ι] [TopologicalSpace E]

theorem IsCadlag.stoppedProcess (hX : IsCadlag (X · ω)) (τ : Ω → WithTop ι) :
    IsCadlag (stoppedProcess X τ · ω) := by sorry

-- Prove2me | Theorems.hex_83.hex_0c.Thm_MeasureTheory_stoppedProcess_congr
-- name    : MeasureTheory.stoppedProcess_congr
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:07:02.47889+00:00
-- url     : https://prove2.me/theorems/830cf02c-67e4-47b6-a052-1b9003566d1e
-- title:
--   Measure Theory: stopped Process congr
-- statement:
--   The source theorem `MeasureTheory.stoppedProcess_congr` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StoppedProcess.lean#L31-L34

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

theorem MeasureTheory.stoppedProcess_congr (h : X ≡ᵐ[P] Y) :
    stoppedProcess X τ ≡ᵐ[P] stoppedProcess Y τ := by sorry

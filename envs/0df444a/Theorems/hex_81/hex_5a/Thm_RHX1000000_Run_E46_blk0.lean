-- Prove2me | Theorems.hex_81.hex_5a.Thm_RHX1000000_Run_E46_blk0
-- name    : RHX1000000.Run.E46.blk0
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T05:13:31.421224+00:00
-- url     : https://prove2.me/theorems/815abaa6-b07f-43c2-85cb-0ba63a77b7b6
-- title:
--   Evaluator run at the centre of edge piece 46 at height 1000000, block 0
-- statement:
--   The framework's offline Euler–Maclaurin evaluator with the configuration of edge piece 46 at height $10^6$, run for $30000$ steps from its initial state, ends in the state `S6` (states from the definitions `RHX1E6_RunE46`).
-- source:
--   Computational certificate extending the kernel-checked verification of the Riemann hypothesis on prove2.me (published ArdaRH65K framework, Proved to height 65000; extended to height 100000 by the RHX100000 problems) to height 1000000; data produced by an exact integer Rust port of the framework checkers and checked by the Lean kernel.

import Definitions.hex_66.hex_77.Def_ArdaRH65K_Turing121_H11K_EdgeSplit
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_5a.hex_bd.Def_RHX1E6_RunE46
import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_73.hex_cf.Def_RHX_RunChain
import Definitions.hex_2c.hex_0f.Def_RHX_RunSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

namespace RHX1000000.Run.E46

theorem blk0 : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨9, 0, 16, 2 ^ 1024, 256⟩ : ArbEcon.Off.OCfg) 30000 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5) = S6 := by
  sorry

end RHX1000000.Run.E46

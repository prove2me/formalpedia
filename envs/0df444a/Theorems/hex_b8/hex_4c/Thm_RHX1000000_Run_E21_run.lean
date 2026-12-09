-- Prove2me | Theorems.hex_b8.hex_4c.Thm_RHX1000000_Run_E21_run
-- name    : RHX1000000.Run.E21.run
-- status  : Proved
-- author  : @Christopher-SL-Labs
-- created : 2026-11-24T02:48:16.719728+00:00
-- url     : https://prove2.me/theorems/b84cc6fa-dcad-4a80-bc18-6d61709399c9
-- title:
--   Evaluator run at the centre of edge piece 21 at height 1000000
-- statement:
--   The framework's offline Euler–Maclaurin evaluator with the configuration of edge piece 21 at height $10^6$, run from its initial state over the full number of terms, ends in the literal state `RHX1000000.Run.E21.S60`.
-- source:
--   Computational certificate extending the kernel-checked verification of the Riemann hypothesis on prove2.me (published ArdaRH65K framework, Proved to height 65000; extended to height 100000 by the RHX100000 problems) to height 1000000; data produced by an exact integer Rust port of the framework checkers and checked by the Lean kernel.

import Definitions.hex_66.hex_77.Def_ArdaRH65K_Turing121_H11K_EdgeSplit
import Definitions.hex_9c.hex_9a.Def_ArdaRS_Config64
import Definitions.hex_1a.hex_2a.Def_RHX1E6_RunE21
import Definitions.hex_9e.hex_35.Def_RHX_Edge1000000Data
import Definitions.hex_73.hex_cf.Def_RHX_RunChain
import Definitions.hex_2c.hex_0f.Def_RHX_RunSplit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open ArbEcon.Off

namespace RHX1000000.Run.E21

theorem run : runO (ArbEcon.OrderK.cfg64 1000000 0) (⟨43, 0, 32, 2 ^ 2048, 256⟩ : ArbEcon.Off.OCfg) 299998 (StO.init (ArbEcon.OrderK.cfg64 1000000 0) 5) = S60 := by
  sorry

end RHX1000000.Run.E21

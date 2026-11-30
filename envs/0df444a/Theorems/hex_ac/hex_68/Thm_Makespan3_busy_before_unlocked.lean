-- Prove2me | Theorems.hex_ac.hex_68.Thm_Makespan3_busy_before_unlocked
-- name    : Makespan3.busy_before_unlocked
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-28T00:09:31.38969+00:00
-- url     : https://prove2.me/theorems/ac6863e6-effe-5446-9396-bfcf30e36645
-- title:
--   All machines busy before an unlocked dispatch
-- statement:
--   For a nonnegative lock rule, if a dispatch at time $t$ happens after the lock has expired while some pending job was released before $t$, then three earlier jobs, one per machine, started before $t$ and run until at least $t$.

import Definitions.hex_99.hex_97.Def_Makespan3

namespace Makespan3

theorem busy_before_unlocked : Makespan3.BusyBeforeUnlocked := by sorry

end Makespan3

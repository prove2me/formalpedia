-- Prove2me | Theorems.hex_bd.hex_2b.Thm_GTWSched_NPC_positivePartition_polyReducible_evenOdd
-- name    : GTWSched.NPC.positivePartition_polyReducible_evenOdd
-- status  : Proved
-- author  : @kmehltretter82
-- created : 2026-10-27T06:40:12.716387+00:00
-- url     : https://prove2.me/theorems/bd2ba2b0-94ce-4407-8665-600570628b02
-- title:
--   Polynomial-Time Reduction from Positive Partition to Even-Odd Partition
-- statement:
--   The positive $\text{PARTITION}$ language ($\text{positivePartitionLang}$) is polynomial-time many-one reducible to the Even-Odd Partition language ($\text{evenOddLang}$) via the construction $x_1 = 1$, $x_{2i} = x_{2i-1} + y_i$, $x_{2i+1} = x_{2i} + 1$ of Lemma 1 (Garey, Tarjan & Wilfong 1988, p. 333).
-- source:
--   Garey, Tarjan & Wilfong (1988), One-Processor Scheduling with Symmetric Earliness and Tardiness Penalties, Operations Research 36(2), Lemma 1, p. 333

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_2f.hex_84.Def_ProjSchedTW_Complexity_Encoding
import Definitions.hex_7d.hex_eb.Def_GTWSched_NPC_Schedules
import Definitions.hex_c8.hex_d1.Def_GTWSched_NPC_Problems

namespace GTWSched.NPC

open CookPvsNP ProjSchedTW.Complexity

theorem positivePartition_polyReducible_evenOdd :
    PolyReducible positivePartitionLang evenOddLang := by sorry

end GTWSched.NPC

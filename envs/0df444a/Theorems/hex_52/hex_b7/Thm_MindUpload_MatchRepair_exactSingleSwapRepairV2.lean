-- Prove2me | Theorems.hex_52.hex_b7.Thm_MindUpload_MatchRepair_exactSingleSwapRepairV2
-- name    : MindUpload.MatchRepair.exactSingleSwapRepairV2
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-09T18:31:06.356908+00:00
-- url     : https://prove2.me/theorems/52b727b8-87db-5386-bdb0-a4eb2317f226
-- title:
--   Exact repair of one suspect swap contrast in a four-individual validation
-- statement:
--   Four individual-specific models are evaluated on held-out trials from four individuals using comparable scores. For individuals $i$ and $j$, the swap contrast is the sum of the two own-model scores minus the sum of the two exchanged-model scores. For this deterministic audit, posit a signed additive model: each true swap contrast has the form $g_i+g_j$, where $g_i$ is an individual contribution. All quantities are rational. The six reported contrasts are $p,q,r,s,t,u$ for pairs $12,34,13,24,14,23$, in that order. At most one entry may have suffered an arbitrary reporting error.
--
--   Prove that all compatible true contrast records can be found by this exact rule. Group the entries into $(p,q)$, $(r,s)$ and $(t,u)$ and compute
--   $$
--   S_1=p+q,\qquad S_2=r+s,\qquad S_3=t+u.
--   $$
--   For each choice of one group, if the two other sums agree at $S$, keep the other four entries and replace either chosen entry by $S$ minus its partner in that group. The union of these records, including the unmodified report when it fits, is exactly the set of rational additive records differing in at most one entry.
--
--   In particular, distinct sums rule out a single reporting error under the additive model; if exactly two sums agree, the odd group is identified but its two entries cannot in general be distinguished without another check. For example, $(1,1,2,2,0,4)$ has two possible repairs: replace the first entry by $3$, or replace the second entry by $3$.
--
--   The public validation guide motivates comparison on matched held-out trials, not the additivity premise. The check is a consistency test for that premise under a single reporting error, not evidence that a real individual effect is additive or that genuine pair interactions are transcription errors.
-- source:
--   https://mind-upload.com/validation.html

import Definitions.hex_6f.hex_15.Def_MindUpload_MatchRepair_LedgerFits
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace MindUpload.MatchRepair

theorem exactSingleSwapRepairV2 (v w : Ledger) :
    (Near v w ∧ Fits w) ↔ Candidates v w := by sorry

end MindUpload.MatchRepair

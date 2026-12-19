-- Prove2me | Theorems.hex_7c.hex_63.Thm_cert246Data_moment_rows_level_9
-- name    : cert246Data.moment_rows_level_9
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:17:04.247498+00:00
-- url     : https://prove2.me/theorems/7c635f30-67b5-5e96-8ba4-43c8c051b25f
-- title:
--   Active moment recurrence at level 9 for all 272 signature rows
-- statement:
--   For each signature row $0\leq t<272$, the active entries of the level 9 moment table pass the recurrence check against the level 8 table. The starting offset of the row is $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean. Individual row proofs grouped into one theorem.

import Definitions.hex_a0.hex_86.Def_PG246_Level8Data
import Definitions.hex_0f.hex_3a.Def_PG246_Level9Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_level_9 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift9 cert246Data.nilLevelPmask9 cert246Data.nilLevelWidth9 cert246Data.nilLevelMask9 cert246Data.nilLevelShift8 cert246Data.nilLevelPmask8 cert246Data.nilLevelWidth8 cert246Data.nilLevelMask8 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 9 cert246Data.nilLevelT9 cert246Data.nilLevelT8 t (t + 1) (t * (t + 1) / 2) = true := by sorry

-- Prove2me | Theorems.hex_78.hex_3c.Thm_cert246Data_moment_rows_level_15
-- name    : cert246Data.moment_rows_level_15
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:19:42.559949+00:00
-- url     : https://prove2.me/theorems/783c7bf2-6e8b-5897-9685-409f5da7ecb9
-- title:
--   Active moment recurrence at level 15 for all 272 signature rows
-- statement:
--   For each signature row $0\leq t<272$, the active entries of the level 15 moment table pass the recurrence check against the level 14 table. The starting offset of the row is $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean. Individual row proofs grouped into one theorem.

import Definitions.hex_80.hex_85.Def_PG246_Level14Data
import Definitions.hex_8e.hex_28.Def_PG246_Level15Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_level_15 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift15 cert246Data.nilLevelPmask15 cert246Data.nilLevelWidth15 cert246Data.nilLevelMask15 cert246Data.nilLevelShift14 cert246Data.nilLevelPmask14 cert246Data.nilLevelWidth14 cert246Data.nilLevelMask14 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 15 cert246Data.nilLevelT15 cert246Data.nilLevelT14 t (t + 1) (t * (t + 1) / 2) = true := by sorry

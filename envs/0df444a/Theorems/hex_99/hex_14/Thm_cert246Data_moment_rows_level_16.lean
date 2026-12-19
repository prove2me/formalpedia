-- Prove2me | Theorems.hex_99.hex_14.Thm_cert246Data_moment_rows_level_16
-- name    : cert246Data.moment_rows_level_16
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:32:08.395291+00:00
-- url     : https://prove2.me/theorems/9914cef1-8917-5174-8a03-dfe93bad6c7a
-- title:
--   Active moment recurrence at level 16 for all 272 signature rows
-- statement:
--   For each signature row $0\leq t<272$, the active entries of the level 16 moment table pass the recurrence check against the level 15 table. The starting offset of the row is $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean. Individual row proofs grouped into one theorem.

import Definitions.hex_8e.hex_28.Def_PG246_Level15Data
import Definitions.hex_c4.hex_e2.Def_PG246_Level16Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_level_16 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift16 cert246Data.nilLevelPmask16 cert246Data.nilLevelWidth16 cert246Data.nilLevelMask16 cert246Data.nilLevelShift15 cert246Data.nilLevelPmask15 cert246Data.nilLevelWidth15 cert246Data.nilLevelMask15 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 16 cert246Data.nilLevelT16 cert246Data.nilLevelT15 t (t + 1) (t * (t + 1) / 2) = true := by sorry

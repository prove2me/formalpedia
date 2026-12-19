-- Prove2me | Theorems.hex_69.hex_bb.Thm_cert246Data_moment_rows_level_10
-- name    : cert246Data.moment_rows_level_10
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:16:39.721083+00:00
-- url     : https://prove2.me/theorems/69bb4dc2-fcdd-57a7-a512-78a2af887f9e
-- title:
--   Active moment recurrence at level 10 for all 272 signature rows
-- statement:
--   For each signature row $0\leq t<272$, the active entries of the level 10 moment table pass the recurrence check against the level 9 table. The starting offset of the row is $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean. Individual row proofs grouped into one theorem.

import Definitions.hex_0f.hex_3a.Def_PG246_Level9Data
import Definitions.hex_ca.hex_3d.Def_PG246_Level10Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_level_10 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift10 cert246Data.nilLevelPmask10 cert246Data.nilLevelWidth10 cert246Data.nilLevelMask10 cert246Data.nilLevelShift9 cert246Data.nilLevelPmask9 cert246Data.nilLevelWidth9 cert246Data.nilLevelMask9 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 10 cert246Data.nilLevelT10 cert246Data.nilLevelT9 t (t + 1) (t * (t + 1) / 2) = true := by sorry

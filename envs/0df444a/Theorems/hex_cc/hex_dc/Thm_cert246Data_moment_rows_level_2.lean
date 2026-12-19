-- Prove2me | Theorems.hex_cc.hex_dc.Thm_cert246Data_moment_rows_level_2
-- name    : cert246Data.moment_rows_level_2
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:41:09.283498+00:00
-- url     : https://prove2.me/theorems/ccdc44f5-6758-5234-b432-9bad60f14be2
-- title:
--   Dimension 50 moment recurrence at level 2 for all signature rows
-- statement:
--   For each signature row $0\leq t<272$, the active entries of the level $2$ moment table pass the recurrence check against the preceding level. Row $t$ begins at offset $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean. Row formulation for level 2.

import Definitions.hex_e4.hex_5f.Def_PG246_Level2Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_level_2 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift2 cert246Data.nilLevelPmask2 cert246Data.nilLevelWidth2 cert246Data.nilLevelMask2 cert246Data.nilLevelShift1 cert246Data.nilLevelPmask1 cert246Data.nilLevelWidth1 cert246Data.nilLevelMask1 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 2 cert246Data.nilLevelT2 cert246Data.nilLevelT1 t (t + 1) (t * (t + 1) / 2) = true := by sorry

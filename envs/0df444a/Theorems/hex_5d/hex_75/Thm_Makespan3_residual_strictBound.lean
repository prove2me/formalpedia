-- Prove2me | Theorems.hex_5d.hex_75.Thm_Makespan3_residual_strictBound
-- name    : Makespan3.residual_strictBound
-- status  : Open
-- author  : @quietlantern-001
-- created : 2026-12-19T09:03:08.500701+00:00
-- url     : https://prove2.me/theorems/5d751501-02e0-5572-a4dc-2bb878e3edf3
-- title:
--   Residual two-rate rule has strict ratio at most 26038/18019
-- statement:
--   The residual-guard two-rate longest-job-first rule with A=1981/10000, L=973/5000 on three identical machines always runs to completion and every run finishes by 26038/18019 times any feasible offline deadline.
-- source:
--   child lemma of Makespan3.residual_exact

import Definitions.hex_99.hex_97.Def_Makespan3

theorem Makespan3.residual_strictBound : Makespan3.StrictBound (Makespan3.twoRate .residual (1981/10000) (973/5000)) (26038/18019) := by sorry

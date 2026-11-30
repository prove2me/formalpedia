-- Prove2me | Theorems.hex_71.hex_95.Thm_FourierJacobi_Analysis_summable_norm_i2_case3c
-- name    : FourierJacobi.Analysis.summable_norm_i2_case3c
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:11:25.01771+00:00
-- url     : https://prove2.me/theorems/7195e365-d39d-5382-8587-04d1b737e17d
-- title:
--   Analysis: summable norm i2 case3c
-- statement:
--   The Analysis construction uses the summable norm i2 case3c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L531-L537
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L531-L537

import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
import Definitions.hex_fe.hex_90.Def_FourierJacobi_Analysis_I2Convergence
import Definitions.hex_f8.hex_01.Def_FourierJacobi_Analysis_I2Complete
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem FourierJacobi.Analysis.summable_norm_i2_case3c (q t d U V T : ℂ)
    (hP : ‖d * T * V * t‖ < 1)
    (hE : ‖(T * V) ^ 2 * t ^ 2‖ < 1) :
    Summable (fun p : I2SpatialRow 5 => ‖i2SpatialTerm q t d U V T 5 p.val‖) := by sorry

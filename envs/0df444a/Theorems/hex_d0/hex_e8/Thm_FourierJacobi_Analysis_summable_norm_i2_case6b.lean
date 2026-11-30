-- Prove2me | Theorems.hex_d0.hex_e8.Thm_FourierJacobi_Analysis_summable_norm_i2_case6b
-- name    : FourierJacobi.Analysis.summable_norm_i2_case6b
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:13:33.233802+00:00
-- url     : https://prove2.me/theorems/d0e8f07a-a567-5a33-86ae-e6dae187cd0f
-- title:
--   Analysis: summable norm i2 case6b
-- statement:
--   The Analysis construction uses the summable norm i2 case6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L903-L908
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L903-L908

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

theorem FourierJacobi.Analysis.summable_norm_i2_case6b (q t d U V T : ℂ)
    (hQ : ‖t ^ 2‖ < 1) :
    Summable (fun p : I2SpatialRow 12 => ‖i2SpatialTerm q t d U V T 12 p.val‖) := by sorry

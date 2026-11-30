-- Prove2me | Theorems.hex_d6.hex_c3.Thm_FourierJacobi_Analysis_summable_norm_i1r2_raw
-- name    : FourierJacobi.Analysis.summable_norm_i1r2_raw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:31:55.768743+00:00
-- url     : https://prove2.me/theorems/d6c3b2bc-ce36-4b71-8deb-8b58553e21fa
-- title:
--   Analysis: summable norm i1r2 raw
-- statement:
--   The Analysis construction uses the summable norm i1r2 raw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I1Complete.lean#L215-L225
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I1Complete.lean#L215-L225

import Definitions.hex_2f.hex_c5.Def_FourierJacobi_Analysis_MasterSeries
import Definitions.hex_dc.hex_0b.Def_FourierJacobi_Analysis_I1Complete
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 2000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem FourierJacobi.Analysis.summable_norm_i1r2_raw (t d U V T : ℂ)  (depth : ℕ)
    (h0 : ‖d * T * V * t‖ < 1)
    (h1 : ‖t ^ 2‖ < 1)
    (h2 : ‖T * U * t ^ 4‖ < 1) :
    Summable (fun p : I1R2Row => ‖i1Raw t d U V T p.val depth‖) := by sorry

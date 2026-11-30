-- Prove2me | Theorems.hex_96.hex_dd.Thm_FourierJacobi_Analysis_hasSum_i2_case6cc_regionTerm
-- name    : FourierJacobi.Analysis.hasSum_i2_case6cc_regionTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:14:40.641594+00:00
-- url     : https://prove2.me/theorems/96dd4f13-f704-520f-a9b6-39846e29e818
-- title:
--   Analysis: has Sum i2 case6cc region Term
-- statement:
--   The Analysis construction uses the has Sum i2 case6cc region Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L1112-L1135
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L1112-L1135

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

theorem FourierJacobi.Analysis.hasSum_i2_case6cc_regionTerm (q t d U V T : ℂ)
    (hq : q * t ^ 2 = 1) (hd : d ≠ 0)
    (hQ : ‖t ^ 2‖ < 1)
    (hN : ‖T * V * t / d‖ < 1)
    : HasSum (fun p : I2SpatialRow 16 => i2SpatialTerm q t d U V T 16 p.val)
      (i2RegionTerm 16 t d (T * U) (T * V)) := by sorry

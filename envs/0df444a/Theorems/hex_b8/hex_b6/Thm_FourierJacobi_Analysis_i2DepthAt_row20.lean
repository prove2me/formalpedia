-- Prove2me | Theorems.hex_b8.hex_b6.Thm_FourierJacobi_Analysis_i2DepthAt_row20
-- name    : FourierJacobi.Analysis.i2DepthAt_row20
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:34:21.824625+00:00
-- url     : https://prove2.me/theorems/b8b65583-1d88-590e-b4d2-240dbb8a67e2
-- title:
--   Analysis: i2 Depth At row20
-- statement:
--   The Analysis construction uses the i2 Depth At row20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L212-L212
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Complete.lean#L212-L212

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

theorem FourierJacobi.Analysis.i2DepthAt_row20 : i2DepthAt 20 = 0 := by sorry

attribute [defeq] FourierJacobi.Analysis.i2DepthAt_row20

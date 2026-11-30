-- Prove2me | Theorems.hex_da.hex_b6.Thm_FourierJacobi_Analysis_i2_cartan_depth_constant
-- name    : FourierJacobi.Analysis.i2_cartan_depth_constant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:16:55.670277+00:00
-- url     : https://prove2.me/theorems/dab625f9-a0d5-401d-ab12-fa0f091006ae
-- title:
--   Analysis: i2 cartan depth constant
-- statement:
--   The Analysis construction uses the i2 cartan depth constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Assembly.lean#L18-L97
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Assembly.lean#L18-L97

import Definitions.hex_f8.hex_01.Def_FourierJacobi_Analysis_I2Complete
import Definitions.hex_e4.hex_cf.Def_FourierJacobi_Analysis_I2Predicates
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_bf.hex_4d.Def_FourierJacobi_Analysis_I2Assembly
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem FourierJacobi.Analysis.i2_cartan_depth_constant (ν : Fin 25) (p : I2SpatialRow ν) (c : ℕ)
    (hc : i2DepthPredicate ν c) :
    cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c =
      cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 (i2DepthAt ν) := by sorry

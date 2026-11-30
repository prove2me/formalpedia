-- Prove2me | Theorems.hex_8c.hex_07.Thm_FourierJacobi_Analysis_i2Case8b_cartan
-- name    : FourierJacobi.Analysis.i2Case8b_cartan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:57:45.202346+00:00
-- url     : https://prove2.me/theorems/8c070e6f-ed62-49c3-9174-0a08760e41d8
-- title:
--   Analysis: i2 Case8b cartan
-- statement:
--   The Analysis construction uses the i2 Case8b cartan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Domains.lean#L578-L584
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I2Domains.lean#L578-L584

import Definitions.hex_02.hex_be.Def_FourierJacobi_Valuations_Cartan
import Mathlib.Tactic.FinCases
import Definitions.hex_ae.hex_de.Def_FourierJacobi_Analysis_I2Domains
set_option autoImplicit false
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

theorem FourierJacobi.Analysis.i2Case8b_cartan (p : I2SpatialRow 20) (c : ℕ) (hc : c = 0) :
    cartanIndices 2 p.val.1 p.val.2.1 p.val.2.2 c = (4, -p.val.1-p.val.2.1-2) := by sorry

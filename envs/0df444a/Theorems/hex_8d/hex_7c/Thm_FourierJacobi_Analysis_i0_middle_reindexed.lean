-- Prove2me | Theorems.hex_8d.hex_7c.Thm_FourierJacobi_Analysis_i0_middle_reindexed
-- name    : FourierJacobi.Analysis.i0_middle_reindexed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T09:51:45.477381+00:00
-- url     : https://prove2.me/theorems/8d7cdff4-f6bc-41fc-b1da-4cc4e6f7d612
-- title:
--   Analysis: i0 middle reindexed
-- statement:
--   The Analysis construction uses the i0 middle reindexed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I0Complete.lean#L193-L219
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I0Complete.lean#L193-L219

import Definitions.hex_56.hex_31.Def_FourierJacobi_Analysis_ValuationSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Definitions.hex_d7.hex_cf.Def_FourierJacobi_Analysis_I0Complete
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem FourierJacobi.Analysis.i0_middle_reindexed (neg : Bool) (t d U V T : ℂ) (n : ℕ × ℕ × ℕ) :
    i0Shell t d U V T (i0MiddleRowEquiv neg n).val =
      ((1 - t ^ 2) ^ 2 * i0KInitial neg t d V T * (T * U * t ^ 2)) *
        (i0KRatio neg t d V T) ^ n.1 * ((T * V) ^ 2 * t ^ 2) ^ n.2.1 *
        (T * U * t ^ 2) ^ n.2.2 := by sorry

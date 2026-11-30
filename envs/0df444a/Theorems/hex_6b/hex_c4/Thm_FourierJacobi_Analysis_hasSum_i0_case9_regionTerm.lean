-- Prove2me | Theorems.hex_6b.hex_c4.Thm_FourierJacobi_Analysis_hasSum_i0_case9_regionTerm
-- name    : FourierJacobi.Analysis.hasSum_i0_case9_regionTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:00:50.768898+00:00
-- url     : https://prove2.me/theorems/6bc4fdba-310a-4ebe-9eb9-90c3d78369ae
-- title:
--   Analysis: has Sum i0 case9 region Term
-- statement:
--   The Analysis construction uses the has Sum i0 case9 region Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I0Complete.lean#L442-L455
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I0Complete.lean#L442-L455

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

theorem FourierJacobi.Analysis.hasSum_i0_case9_regionTerm (t d U V T : ℂ)
    (hN : ‖T * V * t / d‖ < 1) (hE : ‖(T * V) ^ 2 * t ^ 2‖ < 1)
    (hF : ‖T * U * t ^ 2‖ < 1) :
    HasSum (fun p : I0MiddleRow true => i0Shell t d U V T p.val)
      (Algebra.regionTerms t d (T * U) (T * V) 8) := by sorry

-- Prove2me | Theorems.hex_a8.hex_99.Thm_FourierJacobi_Analysis_hasSum_i0_case10_regionTerm
-- name    : FourierJacobi.Analysis.hasSum_i0_case10_regionTerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:02:10.143562+00:00
-- url     : https://prove2.me/theorems/a8998dfb-a811-4274-854f-e7185203292e
-- title:
--   Analysis: has Sum i0 case10 region Term
-- statement:
--   The Analysis construction uses the has Sum i0 case10 region Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I0Complete.lean#L457-L470
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I0Complete.lean#L457-L470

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

theorem FourierJacobi.Analysis.hasSum_i0_case10_regionTerm (t d U V T : ℂ)
    (hN : ‖T * V * t / d‖ < 1) (hF : ‖T * U * t ^ 2‖ < 1)
    (hG : ‖T * U * t ^ 4‖ < 1) :
    HasSum (fun p : I0LowerRow true => i0Shell t d U V T p.val)
      (Algebra.regionTerms t d (T * U) (T * V) 9) := by sorry

-- Prove2me | Theorems.hex_51.hex_5e.Thm_FourierJacobi_Analysis_summable_norm_i1r3c_master
-- name    : FourierJacobi.Analysis.summable_norm_i1r3c_master
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T11:06:38.901807+00:00
-- url     : https://prove2.me/theorems/515ea3b8-9a61-4a6d-b3d0-f8b7c55edcb3
-- title:
--   Analysis: summable norm i1r3c master
-- statement:
--   The Analysis construction uses the summable norm i1r3c master property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I1Assembly.lean#L350-L357
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I1Assembly.lean#L350-L357

import Definitions.hex_2c.hex_a4.Def_FourierJacobi_Analysis_I1Partition
import Definitions.hex_49.hex_0c.Def_FourierJacobi_Analysis_CoreParameters
import Definitions.hex_34.hex_e5.Def_FourierJacobi_Analysis_I1Assembly
set_option autoImplicit false
noncomputable section
open FourierJacobi FourierJacobi.Analysis
open FourierJacobi.Valuations
open FourierJacobi.Algebra
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

theorem FourierJacobi.Analysis.summable_norm_i1r3c_master (q t d U V T : ℂ)
    (ht : t ≠ 0) (hqt : q*t^2=1) (h : GeometricRange t d U V T) :
    Summable (fun p : I1Cell 5 => ‖masterTerm q t d U V T 1 p.val‖) := by sorry

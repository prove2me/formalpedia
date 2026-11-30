-- Prove2me | Theorems.hex_4b.hex_16.Thm_FourierJacobi_Analysis_i1r3b_value_eq
-- name    : FourierJacobi.Analysis.i1r3b_value_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T10:53:38.088247+00:00
-- url     : https://prove2.me/theorems/4b168ebb-c631-4684-a637-2f232828a524
-- title:
--   Analysis: i1r3b value eq
-- statement:
--   The Analysis construction uses the i1r3b value eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I1Assembly.lean#L302-L316
-- source:
--   https://github.com/abhisaha-git/fourier-jacobi-core-evaluation/blob/fb2b788d6271dd6228044b2c4e9e47c891a16762/FourierJacobi/Analysis/I1Assembly.lean#L302-L316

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

theorem FourierJacobi.Analysis.i1r3b_value_eq (q t d U V T : ℂ)
    (ht : t ≠ 0) (hd : d ≠ 0) (hqt : q*t^2=1)
    (h : GeometricRange t d U V T) :
    (((1 - t ^ 2) ^ 3 * d * (T * U) * (T * V) * t) * (1 - d * T * V * t)⁻¹ * (1 - (T * V) ^ 2 * t ^ 2)⁻¹ * (collisionProbability q 0)) = (regionTerm13 t d (T*U) (T*V) (1 - d * (T * V) * t) (1 - (T * V) * t / d) (1 - (T * V)^2 * t^2) (1 - (T * U) * t^2) (1 - (T * U) * t^4)) := by sorry

-- Prove2me | Theorems.hex_d6.hex_98.Thm_GlobalTheory_PolarU_summable_sinhc_series_mat
-- name    : GlobalTheory.PolarU.summable_sinhc_series_mat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:40:05.164152+00:00
-- url     : https://prove2.me/theorems/d698e850-60a6-58d9-9894-5b52d794bbc2
-- title:
--   Polar U: summable sinhc series mat
-- statement:
--   The Polar U construction uses the summable sinhc series mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SinhcAdMulVecOfAdSqEigen.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SinhcAdMulVecOfAdSqEigen.lean#L10-L21

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_a5.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SinhcAdMulVecOfAdSqEigen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
open GlobalTheory GlobalTheory.PolarU
open scoped Matrix.Norms.Operator

theorem GlobalTheory.PolarU.summable_sinhc_series_mat {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Summable fun k : ℕ => (((2 * k + 1).factorial : ℂ)⁻¹) • A ^ (2 * k) := by sorry

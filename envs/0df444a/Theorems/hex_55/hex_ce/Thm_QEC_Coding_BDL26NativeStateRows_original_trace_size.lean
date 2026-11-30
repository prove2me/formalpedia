-- Prove2me | Theorems.hex_55.hex_ce.Thm_QEC_Coding_BDL26NativeStateRows_original_trace_size
-- name    : QEC.Coding.BDL26NativeStateRows.original_trace_size
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-11T05:43:25.495241+00:00
-- url     : https://prove2.me/theorems/55ce928b-7ba5-4123-86c4-136ce3158d27
-- title:
--   BDL26 Native State Rows: original trace size
-- statement:
--   The BDL26 Native State Rows construction uses the original trace size property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeStateRows.lean#L671-L684
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Coding/FiniteAlternatingConstruction/RandomPerturbation/NativeStateRows.lean#L671-L684

import Definitions.hex_34.hex_0c.Def_QEC_Coding_FiniteAlternatingConstruction_NativePresentationGenerator
import Definitions.hex_37.hex_eb.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_PaidRowsComposition
import Definitions.hex_48.hex_3b.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_VariableRelabeling
import Definitions.hex_76.hex_52.Def_QEC_Coding_FiniteAlternatingConstruction_RandomPerturbation_NativeStateRows
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BDL26NativeStateRows
open BDL26FiniteAlternatingCore BDL26FiniteTannerSquare BDL26DecodingGraph
open BDL26RandomPerturbation
open QEC.Coding.ProbabilisticConstruction.SphericalCap
open QEC.Coding.ProbabilisticConstruction.Resampling
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
open scoped Classical
open QEC.Coding.ProbabilisticConstruction

theorem QEC.Coding.BDL26NativeStateRows.original_trace_size (S : OddScale) (n : ℕ) (J : Vertex (P S n) → Space)
    (r lambda : ℝ) (K : ℕ) (T : Samples (Vertex (P S n))) (m : ℕ) :
    (originalTrace S n J r lambda K T m).length=m ∧
      traceWeight (originalTrace S n J r lambda K T m)≤12*m := by sorry

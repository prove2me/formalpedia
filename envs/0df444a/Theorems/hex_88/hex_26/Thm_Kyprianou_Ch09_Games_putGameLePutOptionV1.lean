-- Prove2me | Theorems.hex_88.hex_26.Thm_Kyprianou_Ch09_Games_putGameLePutOptionV1
-- name    : Kyprianou.Ch09.Games.putGameLePutOptionV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T18:44:02.77211+00:00
-- url     : https://prove2.me/theorems/8826b418-ec29-5412-a596-06fc2416372c
-- title:
--   Never cancelling bounds the undiscounted put game by the ordinary put
-- statement:
--   With zero payment at double infinity, the lower value of the penalised put game is no greater than the ordinary perpetual put.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open Kyprianou.Ch09.B1
open scoped NNReal ENNReal

/-- A minimizer who never cancels pays the ordinary perpetual put. Hence
no strictly positive constant low-penalty tail can be the value where that
ordinary put is smaller than the penalty. -/

theorem Kyprianou.Ch09.Games.putGameLePutOptionV1 {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (K δ x : ℝ) (hK : 0 ≤ K) (hδ : 0 ≤ δ) :
    Kyprianou.Ch09.B1.penalisedPutGame P F X K δ x ≤
      Kyprianou.Ch09.B1.optionValue P F X (Kyprianou.Ch09.B1.putGain K) 0 x
        (fun _ => 0) := by sorry

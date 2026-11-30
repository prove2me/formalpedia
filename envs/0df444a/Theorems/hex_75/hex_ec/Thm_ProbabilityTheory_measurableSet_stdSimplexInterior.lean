-- Prove2me | Theorems.hex_75.hex_ec.Thm_ProbabilityTheory_measurableSet_stdSimplexInterior
-- name    : ProbabilityTheory.measurableSet_stdSimplexInterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:17:41.601359+00:00
-- url     : https://prove2.me/theorems/75ec1aa8-ec4a-4a25-ba75-583a471075ec
-- title:
--   Probability Theory: measurable Set std Simplex Interior
-- statement:
--   The `stdSimplexInterior` is a measurable set.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Interior.lean#L30-L40
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/Interior.lean#L30-L40

module
public import Definitions.hex_0b.hex_e1.Def_StdSimplexMeasure_Measure
public import Definitions.hex_74.hex_f3.Def_StdSimplexMeasure_IntrinsicMeasure
public import Definitions.hex_c3.hex_76.Def_StdSimplexMeasure_Interior
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]

theorem ProbabilityTheory.measurableSet_stdSimplexInterior :
    MeasurableSet (stdSimplexInterior (ι := ι)) := by sorry

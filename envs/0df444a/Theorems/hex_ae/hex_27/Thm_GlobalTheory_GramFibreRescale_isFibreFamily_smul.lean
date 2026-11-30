-- Prove2me | Theorems.hex_ae.hex_27.Thm_GlobalTheory_GramFibreRescale_isFibreFamily_smul
-- name    : GlobalTheory.GramFibreRescale.isFibreFamily_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:21:16.777373+00:00
-- url     : https://prove2.me/theorems/ae27b323-f673-5529-a9c6-884657fea4a4
-- title:
--   Gram Fibre Rescale: is Fibre Family smul
-- statement:
--   The Gram Fibre Rescale construction uses the is Fibre Family smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramFibreOfHaar.lean#L11-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsGramFibreOfHaar.lean#L11-L24

import Mathlib
import Definitions.hex_3f.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_FullySplitStabilizers
import Definitions.hex_d8.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_HermitianMassFormula
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_ab.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGramFibreOfHaar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SgAlg GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct ENNReal NNReal
open GlobalTheory GlobalTheory.GramFibreRescale

theorem GlobalTheory.GramFibreRescale.isFibreFamily_smul {V X Y : Type} [TopologicalSpace V] [MeasurableSpace V]
    [TopologicalSpace X] [MeasurableSpace X] {μ : Measure V} {f : V → Y} {ι : X → Y} {U : Set V}
    {ν : Measure X} {B : Set X} {fib : X → Measure V} (h : IsFibreFamily μ f ι U ν B fib)
    (c d : ℝ≥0) (hd : d ≠ 0) :
    IsFibreFamily (c • μ) f ι U (d • ν) B (fun b => (c / d) • fib b) := by sorry

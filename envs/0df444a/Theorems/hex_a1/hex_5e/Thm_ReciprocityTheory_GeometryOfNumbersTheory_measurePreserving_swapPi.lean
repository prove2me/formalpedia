-- Prove2me | Theorems.hex_a1.hex_5e.Thm_ReciprocityTheory_GeometryOfNumbersTheory_measurePreserving_swapPi
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.measurePreserving_swapPi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:13:32.619017+00:00
-- url     : https://prove2.me/theorems/a15eb248-210c-51d5-99af-33f43e82d24e
-- title:
--   Geometry Of Numbers Theory: measure Preserving swap Pi
-- statement:
--   The Geometry Of Numbers Theory construction uses the measure Preserving swap Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStA.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStA.lean#L40-L45

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_5b.hex_12.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_EllipsoidSt
import Definitions.hex_40.hex_d5.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MeasurePreservingSwapPi
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open MeasureTheory Module NumberField Set

theorem ReciprocityTheory.GeometryOfNumbersTheory.measurePreserving_swapPi {ι κ X : Type*} [Fintype ι] [Fintype κ] [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] :
    MeasurePreserving (fun (f : ι → κ → X) (k : κ) (i : ι) => f i k)
      (Measure.pi fun _ : ι => Measure.pi fun _ : κ => ν)
      (Measure.pi fun _ : κ => Measure.pi fun _ : ι => ν) := by sorry

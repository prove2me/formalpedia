-- Prove2me | Theorems.hex_9c.hex_68.Thm_GlobalTheory_GaussMean_OneVec_selfDual_map
-- name    : GlobalTheory.GaussMean.OneVec.selfDual_map
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:40:52.549911+00:00
-- url     : https://prove2.me/theorems/9c684003-c2c6-5d9e-bf0e-23d8fd4711bf
-- title:
--   One Vec: self Dual map
-- statement:
--   The One Vec construction uses the self Dual map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneVectorCcOfSiegelWeil.lean#L19-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/OneVectorCcOfSiegelWeil.lean#L19-L45

import Mathlib
import Definitions.hex_e1.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SiegelMeanCc
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_0c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneVectorCcOfSiegelWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GaussMean GlobalTheory.GaussMean.OneVec
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
variable {X Y : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y] [MeasurableSpace Y] [BorelSpace Y]

theorem GlobalTheory.GaussMean.OneVec.selfDual_map (e : X ≃ₜ+ Y) {ν : Measure X} {χ : X → X → ℂ} {χ' : Y → Y → ℂ}
    (hχ : ∀ s t, χ' (e s) (e t) = χ s t) (h : SelfDual ν χ) : SelfDual (ν.map e) χ' := by sorry

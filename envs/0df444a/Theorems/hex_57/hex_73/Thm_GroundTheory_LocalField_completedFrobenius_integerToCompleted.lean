-- Prove2me | Theorems.hex_57.hex_73.Thm_GroundTheory_LocalField_completedFrobenius_integerToCompleted
-- name    : GroundTheory.LocalField.completedFrobenius_integerToCompleted
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T07:55:41.523079+00:00
-- url     : https://prove2.me/theorems/5773de71-a286-5494-8fcc-f1b32cdaf230
-- title:
--   Local Field: completed Frobenius integer To Completed
-- statement:
--   The Local Field construction uses the completed Frobenius integer To Completed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/CompletedUnramified.lean#L617-L627
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/CompletedUnramified.lean#L617-L627

import Mathlib
import Definitions.hex_b6.hex_a0.Def_GroundTheory_LocalFields_MaximalUnramifiedIntegers
import Definitions.hex_ba.hex_72.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_UnitMulPowAdic
import Definitions.hex_82.hex_ae.Def_GroundTheory_LocalFields_CompletedUnramified
import Theorems.hex_f8.hex_4e.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_ramificationIndex_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open IsLocalRing ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [HasUnramifiedRoots K Ω]
  [IsGalois K Ω]
local notation "𝔼" => maximalUnramifiedExtension K Ω
local notation "𝔹" => CompletedUnramifiedIntegers K Ω

theorem GroundTheory.LocalField.completedFrobenius_integerToCompleted {L : IntermediateField K Ω}
    (hL : IsUnramifiedSubextension L) (x : 𝒪[L]) :
    letI := hL.1
    completedFrobenius K Ω (integerToCompleted K Ω hL.le_maximalUnramifiedExtension x) =
      integerToCompleted K Ω hL.le_maximalUnramifiedExtension
        (integerAlgEquiv K L (frobenius K L hL.ramificationIndex_eq_one) x) := by sorry

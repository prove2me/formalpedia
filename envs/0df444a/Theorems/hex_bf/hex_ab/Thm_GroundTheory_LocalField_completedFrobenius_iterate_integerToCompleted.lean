-- Prove2me | Theorems.hex_bf.hex_ab.Thm_GroundTheory_LocalField_completedFrobenius_iterate_integerToCompleted
-- name    : GroundTheory.LocalField.completedFrobenius_iterate_integerToCompleted
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:01:53.00963+00:00
-- url     : https://prove2.me/theorems/bfabe19f-6d8a-5fd3-9634-6f5acc7c6ca2
-- title:
--   Local Field: completed Frobenius iterate integer To Completed
-- statement:
--   The Local Field construction uses the completed Frobenius iterate integer To Completed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/Descent.lean#L191-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/Descent.lean#L191-L202

import Mathlib
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
import Definitions.hex_82.hex_ae.Def_GroundTheory_LocalFields_CompletedUnramified
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_96.hex_ae.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_DescentPowerSubgroups
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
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
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open scoped Topology
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [HasUnramifiedRoots K Ω]
  [IsGalois K Ω]

theorem GroundTheory.LocalField.completedFrobenius_iterate_integerToCompleted {L : IntermediateField K Ω}
    (hL : IsUnramifiedSubextension L) (k : ℕ) (c : 𝒪[L]) :
    letI := hL.1
    (completedFrobenius K Ω)^[k] (integerToCompleted K Ω hL.le_maximalUnramifiedExtension c) =
      integerToCompleted K Ω hL.le_maximalUnramifiedExtension
        (integerAlgEquiv K L (frobenius K L hL.ramificationIndex_eq_one ^ k) c) := by sorry

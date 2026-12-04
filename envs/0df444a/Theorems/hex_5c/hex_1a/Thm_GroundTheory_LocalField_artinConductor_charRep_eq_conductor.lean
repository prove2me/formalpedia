-- Prove2me | Theorems.hex_5c.hex_1a.Thm_GroundTheory_LocalField_artinConductor_charRep_eq_conductor
-- name    : GroundTheory.LocalField.artinConductor_charRep_eq_conductor
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:01:44.418182+00:00
-- url     : https://prove2.me/theorems/5c1a8bba-30be-58a2-b0e8-0c2efca1e304
-- title:
--   Local Field: artin Conductor char Rep eq conductor
-- statement:
--   The Local Field construction uses the artin Conductor char Rep eq conductor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L155-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorDiscriminant.lean#L155-L163

import Mathlib
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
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
open ValuativeRel Module Representation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]

theorem GroundTheory.LocalField.artinConductor_charRep_eq_conductor (L : IntermediateField K Ω) [FiniteDimensional K L]
    [IsAbelianGalois K L] (ψ : (L ≃ₐ[K] L) →* ℂˣ) (hψ : Function.Injective ψ) :
    artinConductor (charRep ψ) = conductor L := by sorry

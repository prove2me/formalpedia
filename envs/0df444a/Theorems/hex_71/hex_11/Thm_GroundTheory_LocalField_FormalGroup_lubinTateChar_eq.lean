-- Prove2me | Theorems.hex_71.hex_11.Thm_GroundTheory_LocalField_FormalGroup_lubinTateChar_eq
-- name    : GroundTheory.LocalField.FormalGroup.lubinTateChar_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:11:42.419015+00:00
-- url     : https://prove2.me/theorems/711162c7-456b-4be5-bd7f-a2233cc9ed52
-- title:
--   Formal Group: lubin Tate Char eq
-- statement:
--   The Formal Group construction uses the lubin Tate Char eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTowerMaps.lean#L193-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTowerMaps.lean#L193-L218

import Mathlib
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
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
open IntermediateField
open GroundTheory GroundTheory.LocalField
open ValuativeRel
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f g : PowerSeries 𝒪[K]}
variable [IsSepClosed Ω]

theorem GroundTheory.LocalField.FormalGroup.lubinTateChar_eq (hf : IsLubinTateSeries π f) (hg : IsLubinTateSeries π g) {n : ℕ}
    {E : IntermediateField K Ω} (hEf : lubinTateField Ω hπ hf n ≤ E)
    (hEg : lubinTateField Ω hπ hg n ≤ E) (σ : E ≃ₐ[K] E) :
    lubinTateChar hπ hf n hEf σ = lubinTateChar hπ hg n hEg σ := by sorry

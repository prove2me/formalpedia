-- Prove2me | Theorems.hex_7c.hex_b9.Thm_GroundTheory_ProfCoh_ord_eq_of_eq
-- name    : GroundTheory.ProfCoh.ord_eq_of_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:33:49.05853+00:00
-- url     : https://prove2.me/theorems/7cb95474-e0a6-5008-bb1b-b65f8fb4b908
-- title:
--   Prof Coh: ord eq of eq
-- statement:
--   The Prof Coh construction uses the ord eq of eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolPrime.lean#L101-L105

import Mathlib
import Definitions.hex_2d.hex_df.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolUnramified
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Definitions.hex_5d.hex_32.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
open GroundTheory.LocalField.Abstract GroundTheory.LocalField.Abstract.ProfiniteInteger
attribute [local instance 2000] Rep.hV2 Submodule.module Submodule.Quotient.module
variable {K Ω : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]

theorem GroundTheory.ProfCoh.ord_eq_of_eq {E₁ E₂ : IntermediateField K Ω} [FiniteDimensional K E₁] [FiniteDimensional K E₂]
    (h : E₁ = E₂) (y : Ω) (h₁ : y ∈ E₁) (h₂ : y ∈ E₂) :
    ord (⟨y, h₁⟩ : E₁) = ord (⟨y, h₂⟩ : E₂) := by sorry

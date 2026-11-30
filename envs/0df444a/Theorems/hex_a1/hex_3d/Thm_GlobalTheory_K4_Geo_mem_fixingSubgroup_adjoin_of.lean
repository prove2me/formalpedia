-- Prove2me | Theorems.hex_a1.hex_3d.Thm_GlobalTheory_K4_Geo_mem_fixingSubgroup_adjoin_of
-- name    : GlobalTheory.K4.Geo.mem_fixingSubgroup_adjoin_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:45:03.241419+00:00
-- url     : https://prove2.me/theorems/a13da344-4b29-4e87-bbad-b80a66cd5732
-- title:
--   Geo: mem fixing Subgroup adjoin of
-- statement:
--   The Geo construction uses the mem fixing Subgroup adjoin of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixingSubgroupOfIntermediateFieldProperties.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FixingSubgroupOfIntermediateFieldProperties.lean#L12-L20

import Mathlib
import Definitions.hex_12.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsOneCocycleOnSubgroup
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_df.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FixingSubgroupOfIntermediateFieldProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KCoh Polynomial
noncomputable section
open GlobalTheory GlobalTheory.K4 GlobalTheory.K4.Geo
open Topology GlobalTheory.NeedB

theorem GlobalTheory.K4.Geo.mem_fixingSubgroup_adjoin_of {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] (S : Set Ω)
    (g : Ω ≃ₐ[k] Ω) (hg : ∀ x ∈ S, g x = x) : g ∈ (IntermediateField.adjoin k S).fixingSubgroup := by sorry

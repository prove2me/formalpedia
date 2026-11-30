-- Prove2me | Theorems.hex_ad.hex_71.Thm_GlobalTheory_exists_isCompact_open_preimage_eq_of_isInducing
-- name    : GlobalTheory.exists_isCompact_open_preimage_eq_of_isInducing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:32:43.796962+00:00
-- url     : https://prove2.me/theorems/ad71c278-24d7-59cc-a7b3-d12fa2393d04
-- title:
--   Global Theory: exists is Compact open preimage eq of is Inducing
-- statement:
--   The Global Theory construction uses the exists is Compact open preimage eq of is Inducing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactOpenDescendsLocalizationPullback.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactOpenDescendsLocalizationPullback.lean#L9-L15

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_90.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenDescendsLocalizationPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.exists_isCompact_open_preimage_eq_of_isInducing {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PrespectralSpace Y] {f : X → Y} (hf : Topology.IsInducing f) {U : Set X} (hU : IsOpen U) (hc : IsCompact U) :
    ∃ V : Set Y, IsOpen V ∧ IsCompact V ∧ f ⁻¹' V = U := by sorry

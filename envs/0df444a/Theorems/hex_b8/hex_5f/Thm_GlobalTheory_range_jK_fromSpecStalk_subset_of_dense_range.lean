-- Prove2me | Theorems.hex_b8.hex_5f.Thm_GlobalTheory_range_jK_fromSpecStalk_subset_of_dense_range
-- name    : GlobalTheory.range_jK_fromSpecStalk_subset_of_dense_range
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:34:50.997146+00:00
-- url     : https://prove2.me/theorems/b85f2b91-d429-484a-ada0-aa0a6166854a
-- title:
--   Global Theory: range j K from Spec Stalk subset of dense range
-- statement:
--   The Global Theory construction uses the range j K from Spec Stalk subset of dense range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RangeGenericPointStalkSubsetOfDenseOpen.lean#L9-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RangeGenericPointStalkSubsetOfDenseOpen.lean#L9-L41

import Mathlib
import Definitions.hex_ed.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThickTransComp
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_a0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeGenericPointStalkSubsetOfDenseOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory

theorem GlobalTheory.range_jK_fromSpecStalk_subset_of_dense_range {U S : Scheme.{0}} [GlobalTheory.IsNormalScheme S]
    [IsLocallyNoetherian S] (j : U ⟶ S) [IsOpenImmersion j] (hj : Dense (Set.range j)) (s : S) :
    Set.range (ReciprocityTheory.ChartRestriction.G.Out.jK (S.presheaf.stalk s) ≫ S.fromSpecStalk s) ⊆
      Set.range j := by sorry

-- Prove2me | Theorems.hex_4c.hex_a7.Thm_PositivityTheory_Rg_DzCount_exists_maximal_stable_avoiding
-- name    : PositivityTheory.Rg.DzCount.exists_maximal_stable_avoiding
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:28:15.315905+00:00
-- url     : https://prove2.me/theorems/4ca7ed54-0bcb-553b-a705-5d6d4fa98720
-- title:
--   Dz Count: exists maximal stable avoiding
-- statement:
--   The Dz Count construction uses the exists maximal stable avoiding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/ExistsMaximalStableAvoiding.lean#L41-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/GaloisPermutationReps/SubquotientEquivalence/ExistsMaximalStableAvoiding.lean#L41-L55

import Definitions.hex_13.hex_a8.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_IsTypeMap
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_1a.hex_98.Def_Development_WeilBound_RepresentationTheoryGL_GaloisPermutationReps_SubquotientEquivalence_ExistsMaximalStableAvoiding
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.DzCount
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.Rg.DzCount.exists_maximal_stable_avoiding (π : Representation ℂ G V) (x₀ : V) (hx₀ : x₀ ≠ 0) :
    ∃ M : Submodule ℂ V, (∀ g, ∀ v ∈ M, π g v ∈ M) ∧ x₀ ∉ M ∧
      ∀ N : Submodule ℂ V, (∀ g, ∀ v ∈ N, π g v ∈ N) → x₀ ∉ N → M ≤ N → N = M := by sorry

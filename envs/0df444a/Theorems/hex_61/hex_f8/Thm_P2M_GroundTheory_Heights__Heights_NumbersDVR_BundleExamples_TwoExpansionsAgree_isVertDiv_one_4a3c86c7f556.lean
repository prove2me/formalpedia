-- Prove2me | Theorems.hex_61.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_TwoExpansionsAgree_isVertDiv_one_4a3c86c7f556
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_TwoExpansionsAgree_isVertDiv_one_4a3c86c7f556
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:29:32.465138+00:00
-- url     : https://prove2.me/theorems/61f836ec-a778-5915-af49-777954718904
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Two Expansions Agree is Vert Div one 4a3c86c7f556: P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Two Expansions Agree
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Two Expansions Agree is Vert Div one 4a3c86c7f556 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Two Expansions Agree is Vert Div one 4a3c86c7f556 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/TwoExpansionsExample.lean#L50-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/TwoExpansionsExample.lean#L50-L57

import Mathlib
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_e6.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsBisRest
import Definitions.hex_df.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinDivDiffExpansion
import Definitions.hex_87.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_InhabitTer
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_55.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_TwoExpansionsExample
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle)
open GroundTheory.Heights₂.Heights.NumbersDVR.BundleExamples.TwoExpansionsAgree

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_TwoExpansionsAgree_isVertDiv_one_4a3c86c7f556 {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {K : Type}
    [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι O)} (hP : P.IsPrime)
    (b : K → ℤ) : IndefiniteRowSideFullHecke.NumbersDVR.Bundles.IsVertDiv O P (b - b) 1 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BundleExamples».«TwoExpansionsAgree».«isVertDiv_one» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_TwoExpansionsAgree_isVertDiv_one_4a3c86c7f556

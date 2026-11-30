-- Prove2me | Theorems.hex_a5.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_TwoExpansionsAgree_isMultiHomog_one_d50085518e97
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_TwoExpansionsAgree_isMultiHomog_one_d50085518e97
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:10:29.067675+00:00
-- url     : https://prove2.me/theorems/a5e94731-6bba-5bf3-ba7c-da54b90f305a
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Two Expansions Agree is Multi Homog one d50085518e97: P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Two Expansions Agr
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Two Expansions Agree is Multi Homog one d50085518e97 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Bundle Examples Two Expansions Agree is Multi Homog one d50085518e97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/TwoExpansionsExample.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/TwoExpansionsExample.lean#L39-L48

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_TwoExpansionsAgree_isMultiHomog_one_d50085518e97 {R : Type*} [CommRing R] {K : Type} {ι : K → Type} [∀ k, Fintype (ι k)] :
    ReciprocityTheory.ChartRestriction.G.Geo.IsMultiHomog (1 : ReciprocityTheory.ChartRestriction.G.Geo.MRingOver R ι) (fun _ => 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BundleExamples».«TwoExpansionsAgree».«isMultiHomog_one» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BundleExamples_TwoExpansionsAgree_isMultiHomog_one_d50085518e97

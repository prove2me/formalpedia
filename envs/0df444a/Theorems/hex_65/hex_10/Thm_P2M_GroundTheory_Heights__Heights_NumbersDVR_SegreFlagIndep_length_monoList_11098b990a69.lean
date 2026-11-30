-- Prove2me | Theorems.hex_65.hex_10.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_length_monoList_11098b990a69
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_length_monoList_11098b990a69
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:53:17.490794+00:00
-- url     : https://prove2.me/theorems/6510bd3a-0c37-50b8-9e5c-3f2da63dd504
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep length mono List 11098b990a69: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep length mono List 11098b990a69
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep length mono List 11098b990a69 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep length mono List 11098b990a69 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L98-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L98-L101

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral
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
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
variable {K : Type}

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_length_monoList_11098b990a69 {N : ℕ} (d : Fin N → K → ℤ) (α : Fin N →₀ ℕ) :
    (monoList d α).length = α.degree := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagIndep».«length_monoList» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_length_monoList_11098b990a69

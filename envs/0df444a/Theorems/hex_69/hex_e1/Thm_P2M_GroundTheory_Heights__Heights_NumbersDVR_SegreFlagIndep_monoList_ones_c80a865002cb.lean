-- Prove2me | Theorems.hex_69.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_monoList_ones_c80a865002cb
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_monoList_ones_c80a865002cb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:52:21.391577+00:00
-- url     : https://prove2.me/theorems/69e15a11-ae20-40de-852d-d05bef866295
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep mono List ones c80a865002cb: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep mono List ones c80a865002cb
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep mono List ones c80a865002cb construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep mono List ones c80a865002cb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L103-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L103-L114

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_monoList_ones_c80a865002cb {n : ℕ} (Y : Fin n → K → ℤ) :
    monoList Y (∑ j : Fin n, Finsupp.single j 1) = List.ofFn Y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagIndep».«monoList_ones» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_monoList_ones_c80a865002cb

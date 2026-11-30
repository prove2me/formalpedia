-- Prove2me | Theorems.hex_b5.hex_41.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_monoList_append_70ad06d2173e
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_monoList_append_70ad06d2173e
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:52:41.63185+00:00
-- url     : https://prove2.me/theorems/b541e734-10d3-45a2-98c3-5c8780d36468
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep mono List append 70ad06d2173e: P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep mono List append 70ad06d2173e
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep mono List append 70ad06d2173e construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Segre Flag Indep mono List append 70ad06d2173e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L70-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/SegreFlagIndepHomogeneousImpliesGeneral.lean#L70-L96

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_monoList_append_70ad06d2173e {N r : ℕ} (d : Fin N → K → ℤ) (Y : Fin r → K → ℤ) (α : Fin N →₀ ℕ)
    (ν : Fin r →₀ ℕ) :
    monoList (Fin.append d Y) (α.mapDomain (Fin.castAdd r) + ν.mapDomain (Fin.natAdd N)) =
      monoList d α ++ monoList Y ν := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«SegreFlagIndep».«monoList_append» := P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_monoList_append_70ad06d2173e

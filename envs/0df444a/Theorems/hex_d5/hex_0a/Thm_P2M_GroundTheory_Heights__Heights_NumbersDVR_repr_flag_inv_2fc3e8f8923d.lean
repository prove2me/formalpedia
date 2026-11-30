-- Prove2me | Theorems.hex_d5.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_repr_flag_inv_2fc3e8f8923d
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_repr_flag_inv_2fc3e8f8923d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:31:34.229869+00:00
-- url     : https://prove2.me/theorems/d50ae6c1-6ac7-4afa-9d13-52688efa18ec
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR repr flag inv 2fc3e8f8923d: P2 M Ground Theory Heights  Heights Numbers DVR repr flag inv 2fc3e8f8923d
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR repr flag inv 2fc3e8f8923d construction uses the P2 M Ground Theory Heights  Heights Numbers DVR repr flag inv 2fc3e8f8923d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L160-L174
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L160-L174

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {Ω : Type*} [Field Ω] {N : ℕ} {E : Type*} [AddCommGroup E] [Module Ω E] {Φ : Type*} [Field Φ]
  [Algebra Ω Φ]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_repr_flag_inv_2fc3e8f8923d (w w' : Module.Basis (Fin N) Ω E) (hsame : ∀ i j : Fin N, i < j → w.repr (w' i) j = 0) :
    ∀ i j : Fin N, i < j → w'.repr (w i) j = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«repr_flag_inv» := P2M_GroundTheory_Heights__Heights_NumbersDVR_repr_flag_inv_2fc3e8f8923d

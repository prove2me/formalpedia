-- Prove2me | Theorems.hex_a7.hex_06.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_liftPairForm_51410cc3984d
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_liftPairForm_51410cc3984d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T09:49:03.852388+00:00
-- url     : https://prove2.me/theorems/a706b727-d264-5c80-9be5-dcb75c6abdfd
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR is Multi Homog lift Pair Form 51410cc3984d: P2 M Ground Theory Heights  Heights Numbers DVR is Multi Homog lift Pair Form 51410cc3984d
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR is Multi Homog lift Pair Form 51410cc3984d construction uses the P2 M Ground Theory Heights  Heights Numbers DVR is Multi Homog lift Pair Form 51410cc3984d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L23-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L23-L39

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
variable {K : Type} {ι : K → Type} {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {M M' : ℕ} {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_liftPairForm_51410cc3984d [DecidableEq K] {f : MRing ι O} {b : K → ℕ} (hf : IsMultiHomog f b) :
    IsMultiHomog (liftPairForm M M' f) (vdeg b) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«isMultiHomog_liftPairForm» := P2M_GroundTheory_Heights__Heights_NumbersDVR_isMultiHomog_liftPairForm_51410cc3984d

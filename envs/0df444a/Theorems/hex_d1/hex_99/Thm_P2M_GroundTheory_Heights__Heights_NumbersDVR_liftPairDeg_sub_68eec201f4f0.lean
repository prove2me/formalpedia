-- Prove2me | Theorems.hex_d1.hex_99.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_liftPairDeg_sub_68eec201f4f0
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_liftPairDeg_sub_68eec201f4f0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:54:04.003156+00:00
-- url     : https://prove2.me/theorems/d199b0fc-7ce8-5886-babc-750a73747cc4
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR lift Pair Deg sub 68eec201f4f0: P2 M Ground Theory Heights  Heights Numbers DVR lift Pair Deg sub 68eec201f4f0
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR lift Pair Deg sub 68eec201f4f0 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR lift Pair Deg sub 68eec201f4f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L19-L21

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_liftPairDeg_sub_68eec201f4f0 (a b : K → ℤ) : liftPairDeg (a - b) = liftPairDeg a - liftPairDeg b := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«liftPairDeg_sub» := P2M_GroundTheory_Heights__Heights_NumbersDVR_liftPairDeg_sub_68eec201f4f0

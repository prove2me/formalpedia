-- Prove2me | Theorems.hex_8f.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_congr_cycle_77432698596c
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_congr_cycle_77432698596c
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:09.903146+00:00
-- url     : https://prove2.me/theorems/8f9c7634-7c2a-50fa-9b06-2e3959cdf99f
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval congr cycle 77432698596c: P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval congr cycle 77432698596c
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval congr cycle 77432698596c construction uses the P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval congr cycle 77432698596c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L243-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L243-L246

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
variable {K : Type} [DecidableEq K] {ι : K → Type} {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_congr_cycle_77432698596c {n Z Z' : Ideal (MRing ι O) → ℤ} (h : ∀ W, Z W * n W = Z' W * n W) :
    cycEval n Z = cycEval n Z' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«cycEval_congr_cycle» := P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_congr_cycle_77432698596c

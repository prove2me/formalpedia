-- Prove2me | Theorems.hex_d6.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_zero_fun_07c3540f36fd
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_zero_fun_07c3540f36fd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:39:08.640906+00:00
-- url     : https://prove2.me/theorems/d6f5c1db-ba10-56da-96bc-4c908e64b3a5
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval zero fun 07c3540f36fd: P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval zero fun 07c3540f36fd
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval zero fun 07c3540f36fd construction uses the P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval zero fun 07c3540f36fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L240-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PSegreFlagCutTools.lean#L240-L241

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

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_zero_fun_07c3540f36fd (Z : Ideal (MRing ι O) → ℤ) : cycEval (fun _ => 0) Z = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«cycEval_zero_fun» := P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_zero_fun_07c3540f36fd

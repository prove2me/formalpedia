-- Prove2me | Theorems.hex_94.hex_12.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftGraphFactor_isSmoothHerm_fsLineZ_dafea534e555
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftGraphFactor_isSmoothHerm_fsLineZ_dafea534e555
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:42:08.557955+00:00
-- url     : https://prove2.me/theorems/9412374e-95fc-57c6-bedc-074069705b1d
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Graph Factor is Smooth Herm fs Line Z dafea534e555: P2 M Ground Theory Heights  Heights Targets Lift Graph Factor is Smooth Herm fs Line Z dafea534e555
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Graph Factor is Smooth Herm fs Line Z dafea534e555 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Graph Factor is Smooth Herm fs Line Z dafea534e555 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphFactor.lean#L63-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLiftGraphFactor.lean#L63-L71

import Mathlib
import Definitions.hex_d2.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftGraphFactor
import Definitions.hex_07.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphMetric
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_1e.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLiftGraphFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.Targets.LiftGraphFactor
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftGraphFactor_isSmoothHerm_fsLineZ_dafea534e555 (n : K → ℤ) : IsSmoothHerm (fsLineZ (ι := ι) n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftGraphFactor».«isSmoothHerm_fsLineZ» := P2M_GroundTheory_Heights__Heights_Targets_LiftGraphFactor_isSmoothHerm_fsLineZ_dafea534e555

-- Prove2me | Theorems.hex_9a.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_coneRatios_eq_48efd30e1220
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_coneRatios_eq_48efd30e1220
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T22:58:50.481772+00:00
-- url     : https://prove2.me/theorems/9abae371-d52f-56d5-889f-431e32dfd2de
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Arith Var cone Ratios eq 48efd30e1220: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Arith Var cone Ratios eq 48efd30e1220
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Arith Var cone Ratios eq 48efd30e1220 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Arith Var cone Ratios eq 48efd30e1220 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagArithVar.lean#L48-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagArithVar.lean#L48-L59

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_22.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagRatioTrdeg
import Definitions.hex_52.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PGenLeadMinorNeZero
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_06.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Assembly
import Definitions.hex_00.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagArithVar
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter GroundTheory.Heights₂.Heights.CoordinateConeArithVar
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagArithVar
variable (Ψ : Type) (N : ℕ)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_coneRatios_eq_48efd30e1220 : coneRatios (yFl Ψ N) (leadIdx Ψ N) = Set.range (flagMinorRatio ℚ Ψ N) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagArithVar».«coneRatios_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_coneRatios_eq_48efd30e1220

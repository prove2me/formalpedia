-- Prove2me | Theorems.hex_59.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toFlag_onePipe_7885b6df6b37
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toFlag_onePipe_7885b6df6b37
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:51:06.300306+00:00
-- url     : https://prove2.me/theorems/59f96c60-2430-41d1-bfb3-763282976441
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass to Flag one Pipe 7885b6df6b37: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass to Flag one Pipe 7885b6df6b37
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass to Flag one Pipe 7885b6df6b37 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass to Flag one Pipe 7885b6df6b37 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L138-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L138-L149

import Mathlib
import Definitions.hex_58.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsFlagGrassSteps
import Definitions.hex_53.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageCoord
import Definitions.hex_97.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFlagImageGrass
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 Matrix
open GroundTheory.Heights₂.Heights.LowerBoundFree.FlagImageGrass
variable (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N j : ℕ) (hN : j + (N - j) = N)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toFlag_onePipe_7885b6df6b37 (t : Fin (Fintype.card Ψ)) :
    (onePipe (genZ Ψ N j t)).map (toFlag Ψ N j hN) =
      (genLead Ψ N j hN ((Fintype.equivFin Ψ).symm t))⁻¹ * genTopF Ψ N j hN ((Fintype.equivFin Ψ).symm t) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagImageGrass».«toFlag_onePipe» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toFlag_onePipe_7885b6df6b37

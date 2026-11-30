-- Prove2me | Theorems.hex_aa.hex_78.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toOnePipe_minor_c9dbfdf65261
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toOnePipe_minor_c9dbfdf65261
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:50:04.96348+00:00
-- url     : https://prove2.me/theorems/aa782fb1-f0ff-57e4-8bbf-72c9ad9a2f99
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass to One Pipe minor c9dbfdf65261: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass to One Pipe minor c9dbfdf652
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass to One Pipe minor c9dbfdf65261 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass to One Pipe minor c9dbfdf65261 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L101-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L101-L108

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toOnePipe_minor_c9dbfdf65261 (p : Σ _ : Fin (Fintype.card Ψ), PlIdx j (N - j)) :
    toOnePipe Ψ N j hN (colsOf (genTop Ψ N j hN ((Fintype.equivFin Ψ).symm p.1)) p.2).det =
      GroundTheory.Heights₂.Heights.grassPolyCoord (Fintype.card Ψ) j (N - j) p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagImageGrass».«toOnePipe_minor» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_toOnePipe_minor_c9dbfdf65261

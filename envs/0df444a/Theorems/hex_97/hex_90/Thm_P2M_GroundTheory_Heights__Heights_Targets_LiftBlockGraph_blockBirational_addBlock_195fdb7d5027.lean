-- Prove2me | Theorems.hex_97.hex_90.Thm_P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_blockBirational_addBlock_195fdb7d5027
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_blockBirational_addBlock_195fdb7d5027
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:46:25.187316+00:00
-- url     : https://prove2.me/theorems/9790f6b4-1817-5edd-a5c9-e245563766a5
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lift Block Graph block Birational add Block 195fdb7d5027: P2 M Ground Theory Heights  Heights Targets Lift Block Graph block Birational add Block 195fdb7d50
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lift Block Graph block Birational add Block 195fdb7d5027 construction uses the P2 M Ground Theory Heights  Heights Targets Lift Block Graph block Birational add Block 195fdb7d5027 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockGraph.lean#L128-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/LiftBlockGraph.lean#L128-L147

import Mathlib
import Definitions.hex_fd.hex_13.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLiftBlockDatum
import Definitions.hex_40.hex_85.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCoordArithOfFnField
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_68.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_LiftBlockGraph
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Targets.LiftBlockGraph
variable {K : Type} {ι : K → Type} {Ω : Type} [Field Ω]
variable [CharZero Ω] [Fintype K] [∀ k, Fintype (ι k)]
omit [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_blockBirational_addBlock_195fdb7d5027 [DecidableEq K] {ι' : Type} [Fintype ι'] (y : (Σ k, ι k) → Ω) (x' : ι' → Ω)
    (hb : Birational (fun p : Σ _ : Unit, ι' => x' p.2)) :
    BlockBirational (addBlock y (liftCoords x')) (none : Option K) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LiftBlockGraph».«blockBirational_addBlock» := P2M_GroundTheory_Heights__Heights_Targets_LiftBlockGraph_blockBirational_addBlock_195fdb7d5027

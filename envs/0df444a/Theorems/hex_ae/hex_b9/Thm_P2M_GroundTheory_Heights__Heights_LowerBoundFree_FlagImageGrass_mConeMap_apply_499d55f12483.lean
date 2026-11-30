-- Prove2me | Theorems.hex_ae.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_mConeMap_apply_499d55f12483
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_mConeMap_apply_499d55f12483
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:50:53.980619+00:00
-- url     : https://prove2.me/theorems/aeb9188d-bf01-427c-8ec1-d3ff676b0d91
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass m Cone Map apply 499d55f12483: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass m Cone Map apply 499d55f12483
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass m Cone Map apply 499d55f12483 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass m Cone Map apply 499d55f12483 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L18-L21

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
variable {K : Type} {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_mConeMap_apply_499d55f12483 [Fintype K] [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω)
    (F : MRing ι) :
    mConeMap y F = eval₂ (Int.castRingHom _) (fun p => C (y p) * X p.1 : (Σ k, ι k) → MvPolynomial K Ω) F := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagImageGrass».«mConeMap_apply» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_mConeMap_apply_499d55f12483

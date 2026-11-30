-- Prove2me | Theorems.hex_77.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_cone_map_eq_zero_iff_966c71e2db1f
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_cone_map_eq_zero_iff_966c71e2db1f
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:51:32.900475+00:00
-- url     : https://prove2.me/theorems/77bfe6aa-1d6a-4ae7-97e3-c98a3ef0d615
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass cone map eq zero iff 966c71e2db1f: P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass cone map eq zero iff 966c
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass cone map eq zero iff 966c71e2db1f construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Flag Image Grass cone map eq zero iff 966c71e2db1f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PFlagImageGrass.lean#L37-L42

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_cone_map_eq_zero_iff_966c71e2db1f {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (hφ : Function.Injective φ) (y : (Σ k, ι k) → A) (F : MvPolynomial (Σ k, ι k) ℤ) :
    eval₂ (Int.castRingHom _) (fun p => C (φ (y p)) * X p.1 : (Σ k, ι k) → MvPolynomial K B) F = 0 ↔
      eval₂ (Int.castRingHom _) (fun p => C (y p) * X p.1 : (Σ k, ι k) → MvPolynomial K A) F = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«FlagImageGrass».«cone_map_eq_zero_iff» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagImageGrass_cone_map_eq_zero_iff_966c71e2db1f

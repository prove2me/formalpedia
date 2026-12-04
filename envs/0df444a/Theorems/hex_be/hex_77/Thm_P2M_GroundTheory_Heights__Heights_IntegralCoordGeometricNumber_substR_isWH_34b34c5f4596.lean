-- Prove2me | Theorems.hex_be.hex_77.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_substR_isWH_34b34c5f4596
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_substR_isWH_34b34c5f4596
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:59:44.173534+00:00
-- url     : https://prove2.me/theorems/be77c616-2c03-584e-b612-3ade2048d2de
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Geometric Number subst R is WH 34b34c5f4596: P2 M Ground Theory Heights  Heights Integral Coord Geometric Number subst R is WH 34b34c5f4596
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Geometric Number subst R is WH 34b34c5f4596 construction uses the P2 M Ground Theory Heights  Heights Integral Coord Geometric Number subst R is WH 34b34c5f4596 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordGeoNum.lean#L63-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordGeoNum.lean#L63-L78

import Mathlib
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_08.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordGeoNum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordGeometricNumber
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]
omit [DecidableEq T] [DecidableEq T₂]

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_substR_isWH_34b34c5f4596 (R : Type) [CommRing R] (A : Matrix T T₂ ℤ) {f : MRingOver R (dualBlocks T₂)}
    {m : Unit → ℕ} (hf : IsWeightedHomogeneous (NumbersDVR.blockWeight (dualBlocks T₂)) f m) :
    IsWeightedHomogeneous (NumbersDVR.blockWeight (dualBlocks T)) (substR R A f) m := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordGeometricNumber».«substR_isWH» := P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_substR_isWH_34b34c5f4596

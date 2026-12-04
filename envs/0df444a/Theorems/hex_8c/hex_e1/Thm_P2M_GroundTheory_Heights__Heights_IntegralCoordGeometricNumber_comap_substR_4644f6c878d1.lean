-- Prove2me | Theorems.hex_8c.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_comap_substR_4644f6c878d1
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_comap_substR_4644f6c878d1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:00:13.370655+00:00
-- url     : https://prove2.me/theorems/8ce16789-c7cd-53c4-be33-85d479d9e165
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Geometric Number comap subst R 4644f6c878d1: P2 M Ground Theory Heights  Heights Integral Coord Geometric Number comap subst R 4644f6c878d1
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Geometric Number comap subst R 4644f6c878d1 construction uses the P2 M Ground Theory Heights  Heights Integral Coord Geometric Number comap subst R 4644f6c878d1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordGeoNum.lean#L80-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordGeoNum.lean#L80-L90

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

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_comap_substR_4644f6c878d1 (R : Type) [CommRing R] {A : Matrix T T₂ ℤ} {B : Matrix T₂ T ℤ}
    (hAB : A * B = 1) (hBA : B * A = 1) (V : Ideal (MRingOver R (dualBlocks T))) :
    V.comap (substR R A) = V.map (substR R B) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordGeometricNumber».«comap_substR» := P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_comap_substR_4644f6c878d1

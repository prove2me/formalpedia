-- Prove2me | Theorems.hex_71.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_hilbFn_comap_065dede0f87a
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_hilbFn_comap_065dede0f87a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:00:44.171152+00:00
-- url     : https://prove2.me/theorems/715f10c4-7c7e-51a8-9a52-4fb10582653b
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Geometric Number hilb Fn comap 065dede0f87a: P2 M Ground Theory Heights  Heights Integral Coord Geometric Number hilb Fn comap 065dede0f87a
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Geometric Number hilb Fn comap 065dede0f87a construction uses the P2 M Ground Theory Heights  Heights Integral Coord Geometric Number hilb Fn comap 065dede0f87a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordGeoNum.lean#L105-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordGeoNum.lean#L105-L141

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

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_hilbFn_comap_065dede0f87a (F : Type) [Field F] {A : Matrix T T₂ ℤ} {B : Matrix T₂ T ℤ}
    (hAB : A * B = 1) (hBA : B * A = 1) (Q : Ideal (MRingOver F (dualBlocks T))) :
    NumbersDVR.hilbFn (Q.comap (substR F A)) = NumbersDVR.hilbFn Q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordGeometricNumber».«hilbFn_comap» := P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_hilbFn_comap_065dede0f87a

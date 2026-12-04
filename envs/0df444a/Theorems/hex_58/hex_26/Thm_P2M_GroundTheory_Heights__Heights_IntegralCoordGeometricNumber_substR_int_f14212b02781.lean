-- Prove2me | Theorems.hex_58.hex_26.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_substR_int_f14212b02781
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_substR_int_f14212b02781
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:00:59.256678+00:00
-- url     : https://prove2.me/theorems/582618a9-da55-5450-983c-061ab93d1f58
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coord Geometric Number subst R int f14212b02781: P2 M Ground Theory Heights  Heights Integral Coord Geometric Number subst R int f14212b02781
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coord Geometric Number subst R int f14212b02781 construction uses the P2 M Ground Theory Heights  Heights Integral Coord Geometric Number subst R int f14212b02781 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordGeoNum.lean#L21-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordGeoNum.lean#L21-L23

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
omit [Fintype T₂] [DecidableEq T] [DecidableEq T₂]

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_substR_int_f14212b02781 (A : Matrix T T₂ ℤ) : substR ℤ A = intCoordSubst A := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordGeometricNumber».«substR_int» := P2M_GroundTheory_Heights__Heights_IntegralCoordGeometricNumber_substR_int_f14212b02781

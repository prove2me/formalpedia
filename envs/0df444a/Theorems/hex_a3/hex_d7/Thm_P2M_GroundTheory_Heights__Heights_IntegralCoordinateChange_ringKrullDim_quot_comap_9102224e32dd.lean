-- Prove2me | Theorems.hex_a3.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_ringKrullDim_quot_comap_9102224e32dd
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_ringKrullDim_quot_comap_9102224e32dd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:41:47.754506+00:00
-- url     : https://prove2.me/theorems/a3d74df4-2d45-5e56-85a5-db757d44df35
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coordinate Change ring Krull Dim quot comap 9102224e32dd: P2 M Ground Theory Heights  Heights Integral Coordinate Change ring Krull Dim quot comap 9102224e
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coordinate Change ring Krull Dim quot comap 9102224e32dd construction uses the P2 M Ground Theory Heights  Heights Integral Coordinate Change ring Krull Dim quot comap 9102224e32dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L158-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L158-L163

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.IntegralCoordinateChange
variable {T T₂ : Type} [Fintype T] [DecidableEq T] [Fintype T₂] [DecidableEq T₂]

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_ringKrullDim_quot_comap_9102224e32dd {A : Matrix T T₂ ℤ} {B : Matrix T₂ T ℤ} (hAB : A * B = 1) (hBA : B * A = 1)
    (Q : Ideal (MRing (dualBlocks T))) :
    ringKrullDim (MRing (dualBlocks T₂) ⧸ Q.comap (intCoordSubst A)) =
      ringKrullDim (MRing (dualBlocks T) ⧸ Q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordinateChange».«ringKrullDim_quot_comap» := P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_ringKrullDim_quot_comap_9102224e32dd

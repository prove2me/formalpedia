-- Prove2me | Theorems.hex_60.hex_04.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isArithVar_comap_84a9ce80286e
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isArithVar_comap_84a9ce80286e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:42:21.219418+00:00
-- url     : https://prove2.me/theorems/60045b59-ee71-5436-98f1-88346ef9fe5a
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coordinate Change is Arith Var comap 84a9ce80286e: P2 M Ground Theory Heights  Heights Integral Coordinate Change is Arith Var comap 84a9ce80286e
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coordinate Change is Arith Var comap 84a9ce80286e construction uses the P2 M Ground Theory Heights  Heights Integral Coordinate Change is Arith Var comap 84a9ce80286e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L165-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L165-L173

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

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isArithVar_comap_84a9ce80286e {A : Matrix T T₂ ℤ} {B : Matrix T₂ T ℤ} (hAB : A * B = 1) (hBA : B * A = 1)
    {Q : Ideal (MRing (dualBlocks T))} {d : ℕ} (hQ : Geo.IsArithVar Q d) :
    Geo.IsArithVar (Q.comap (intCoordSubst A)) d := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordinateChange».«isArithVar_comap» := P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_isArithVar_comap_84a9ce80286e

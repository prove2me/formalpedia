-- Prove2me | Theorems.hex_5c.hex_26.Thm_P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_hermLine_ext_e5fb15b18c25
-- name    : P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_hermLine_ext_e5fb15b18c25
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T10:42:19.784538+00:00
-- url     : https://prove2.me/theorems/5c2610e1-5254-52a2-ac5b-06bbe4bcc83d
-- title:
--   P2 M Ground Theory Heights  Heights Integral Coordinate Change herm Line ext e5fb15b18c25: P2 M Ground Theory Heights  Heights Integral Coordinate Change herm Line ext e5fb15b18c25
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Coordinate Change herm Line ext e5fb15b18c25 construction uses the P2 M Ground Theory Heights  Heights Integral Coordinate Change herm Line ext e5fb15b18c25 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L18-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PIntCoordChange.lean#L18-L24

import Mathlib
import Definitions.hex_9a.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordChange
import Definitions.hex_b6.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordGeoNum
import Definitions.hex_40.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsIntCoordArInt
import Definitions.hex_ba.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSpecialMultAt
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_d0.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PIntCoordChange
import Theorems.hex_40.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_TopDualMetricChange_hermLine_ext_becd6d44a974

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

theorem P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_hermLine_ext_e5fb15b18c25 {ι : Unit → Type} [∀ k, Fintype (ι k)] {L M : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι}
    (ha : L.a = M.a) (hh : L.h = M.h) : L = M := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralCoordinateChange».«hermLine_ext» := P2M_GroundTheory_Heights__Heights_IntegralCoordinateChange_hermLine_ext_e5fb15b18c25

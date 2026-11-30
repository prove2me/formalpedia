-- Prove2me | Theorems.hex_69.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_CurveIsOrbit_full_b1bff062d6dd
-- name    : P2M_GroundTheory_Heights__Heights_CurveIsOrbit_full_b1bff062d6dd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:46.168023+00:00
-- url     : https://prove2.me/theorems/697c8534-cab4-520c-8406-6f728dc14a5c
-- title:
--   P2 M Ground Theory Heights  Heights Curve Is Orbit full b1bff062d6dd: P2 M Ground Theory Heights  Heights Curve Is Orbit full b1bff062d6dd
-- statement:
--   The P2 M Ground Theory Heights  Heights Curve Is Orbit full b1bff062d6dd construction uses the P2 M Ground Theory Heights  Heights Curve Is Orbit full b1bff062d6dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/PCurveIsOrbit.lean#L71-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/PCurveIsOrbit.lean#L71-L80

import Mathlib
import Definitions.hex_b0.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveIsOrbit
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_50.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseChart
import Definitions.hex_46.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCurve
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
import Theorems.hex_90.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_OrbitCurve_full_3c2dbdc5d679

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G
noncomputable section
open GroundTheory.Heights₂.Heights.CurveIsOrbit
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
attribute [local instance] MvPolynomial.weightedGradedAlgebra

theorem P2M_GroundTheory_Heights__Heights_CurveIsOrbit_full_b1bff062d6dd : CurveIsOrbit.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CurveIsOrbit».«full» := P2M_GroundTheory_Heights__Heights_CurveIsOrbit_full_b1bff062d6dd

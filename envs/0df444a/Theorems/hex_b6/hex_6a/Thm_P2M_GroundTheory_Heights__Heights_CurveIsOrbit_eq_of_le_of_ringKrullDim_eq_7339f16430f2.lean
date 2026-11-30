-- Prove2me | Theorems.hex_b6.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_CurveIsOrbit_eq_of_le_of_ringKrullDim_eq_7339f16430f2
-- name    : P2M_GroundTheory_Heights__Heights_CurveIsOrbit_eq_of_le_of_ringKrullDim_eq_7339f16430f2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T13:54:18.066474+00:00
-- url     : https://prove2.me/theorems/b66a12fc-f1b2-4741-9729-c8b60e7a6772
-- title:
--   P2 M Ground Theory Heights  Heights Curve Is Orbit eq of le of ring Krull Dim eq 7339f16430f2: P2 M Ground Theory Heights  Heights Curve Is Orbit eq of le of ring Krull Dim eq 7339f16430f2
-- statement:
--   The P2 M Ground Theory Heights  Heights Curve Is Orbit eq of le of ring Krull Dim eq 7339f16430f2 construction uses the P2 M Ground Theory Heights  Heights Curve Is Orbit eq of le of ring Krull Dim eq 7339f16430f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/PCurveIsOrbit.lean#L50-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/PCurveIsOrbit.lean#L50-L69

import Mathlib
import Definitions.hex_b0.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveIsOrbit
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
import Definitions.hex_50.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseChart
import Definitions.hex_46.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitCurve
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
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

theorem P2M_GroundTheory_Heights__Heights_CurveIsOrbit_eq_of_le_of_ringKrullDim_eq_7339f16430f2 {R : Type*} [CommRing R] {W W' : Ideal R} [W.IsPrime]
    (hle : W ≤ W') {d : ℕ} (hW : ringKrullDim (R ⧸ W) = d) (hW' : ringKrullDim (R ⧸ W') = d) :
    W = W' := by sorry

alias «GroundTheory».«Heights₂».«Heights».«CurveIsOrbit».«eq_of_le_of_ringKrullDim_eq» := P2M_GroundTheory_Heights__Heights_CurveIsOrbit_eq_of_le_of_ringKrullDim_eq_7339f16430f2

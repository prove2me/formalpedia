-- Prove2me | Theorems.hex_c6.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_OrbitChartMult_betaB_X_292343fa3182
-- name    : P2M_GroundTheory_Heights__Heights_OrbitChartMult_betaB_X_292343fa3182
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T09:39:49.089073+00:00
-- url     : https://prove2.me/theorems/c6b35b1b-93de-50df-9fbd-bbf95e0b0032
-- title:
--   P2 M Ground Theory Heights  Heights Orbit Chart Mult beta B X 292343fa3182: P2 M Ground Theory Heights  Heights Orbit Chart Mult beta B X 292343fa3182
-- statement:
--   The P2 M Ground Theory Heights  Heights Orbit Chart Mult beta B X 292343fa3182 construction uses the P2 M Ground Theory Heights  Heights Orbit Chart Mult beta B X 292343fa3182 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightComparison/POrbitChartMult.lean#L94-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightComparison/POrbitChartMult.lean#L94-L99

import Mathlib
import Definitions.hex_d2.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitChartMultLemmas
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_aa.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_POrbitChartMult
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
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G IsLocalRing
noncomputable section
open GroundTheory.Heights₂.Heights.OrbitChartMult
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {O : Type*} [CommRing O] [IsDomain O]
variable {Fε : Type*} [FunLike Fε (MvPolynomial (Coord n) ℤ) O]
  [RingHomClass Fε (MvPolynomial (Coord n) ℤ) O] (ε : Fε)
  (γ : MvPolynomial (Coord n) ℤ →+* MvPolynomial ι O)
  (hγ : ∀ {F : MvPolynomial (Coord n) ℤ} {d : ι → ℕ}, IsWeightedHomogeneous (coordDeg n) F d →
    γ F = C (ε F) * ∏ k, X k ^ d k)
  (V : Ideal (MvPolynomial (Coord n) ℤ)) [(V.map ε).IsPrime]
include hγ
omit [IsDomain O] [RingHomClass Fε (MvPolynomial (Coord n) ℤ) O]

theorem P2M_GroundTheory_Heights__Heights_OrbitChartMult_betaB_X_292343fa3182 (p : Coord n) :
    betaB γ (V.map ε) (X p) = algebraMap (MvPolynomial ι O) (locB ι (V.map ε))
      (C (ε (X p)) * X p.1) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«OrbitChartMult».«betaB_X» := P2M_GroundTheory_Heights__Heights_OrbitChartMult_betaB_X_292343fa3182

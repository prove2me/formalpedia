-- Prove2me | Theorems.hex_69.hex_50.Thm_P2M_GroundTheory_Heights__Heights_IntegralSection_noCommonZero_of_nonzeroAt_169afa7037c4
-- name    : P2M_GroundTheory_Heights__Heights_IntegralSection_noCommonZero_of_nonzeroAt_169afa7037c4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T07:55:24.717006+00:00
-- url     : https://prove2.me/theorems/6950ad2f-a159-4ece-8181-4211dfde7492
-- title:
--   P2 M Ground Theory Heights  Heights Integral Section no Common Zero of nonzero At 169afa7037c4: P2 M Ground Theory Heights  Heights Integral Section no Common Zero of nonzero At 169afa7037c4
-- statement:
--   The P2 M Ground Theory Heights  Heights Integral Section no Common Zero of nonzero At 169afa7037c4 construction uses the P2 M Ground Theory Heights  Heights Integral Section no Common Zero of nonzero At 169afa7037c4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/MemMCoordIdealIffOfIsWeightedHomogeneous.lean#L548-L566
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/MemMCoordIdealIffOfIsWeightedHomogeneous.lean#L548-L566

import Mathlib
import Definitions.hex_7e.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Statements
import Definitions.hex_d2.hex_12.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_IsSaturatedFirstCoordinateLine
import Definitions.hex_7f.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_Height
import Definitions.hex_b0.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_CurveIsOrbit
import Definitions.hex_20.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_NoCommonZeroComplex
import Definitions.hex_46.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Reading
import Definitions.hex_83.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_MemMCoordIdealIffOfIsWeightedHomogeneous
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
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G
open scoped ContDiff
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

theorem P2M_GroundTheory_Heights__Heights_IntegralSection_noCommonZero_of_nonzeroAt_169afa7037c4 (hS : NoCommonZeroComplex.Statement)
    {P : ArithVariety n} {a : ι → ℤ} {J : ℕ} (s : Fin J → IntegralSection P a)
    {Ω : Type*} [Field Ω] {y : Coord n → Ω} (hy : Geo.mCoordIdeal (ι := blockIdx n) y = P.ideal)
    (h : ∀ x ∈ P.points (AlgebraicClosure ℚ), ∃ j, (s j).NonzeroAt x) :
    IndefiniteRowSideFullHecke.HeightsSet.NoCommonZero (ι := blockIdx n) P.ideal y a fun j ↦ (s j).valueAt y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IntegralSection».«noCommonZero_of_nonzeroAt» := P2M_GroundTheory_Heights__Heights_IntegralSection_noCommonZero_of_nonzeroAt_169afa7037c4

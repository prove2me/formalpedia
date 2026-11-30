-- Prove2me | Theorems.hex_9d.hex_5b.Thm_LevelTowerAlt_dim_le
-- name    : LevelTowerAlt.dim_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:19:05.416129+00:00
-- url     : https://prove2.me/theorems/9d5b455c-fca2-539c-bacb-e74c393abdf5
-- title:
--   Level Tower Alt: dim le
-- statement:
--   The Level Tower Alt construction uses the dim le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsCurvePoint.lean#L77-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/ExistsCurvePoint.lean#L77-L106

import Mathlib
import Definitions.hex_4b.hex_a1.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalZeroOfMem
import Definitions.hex_d4.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PFunctionFieldFinite
import Definitions.hex_be.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PMChartTrdeg
import Definitions.hex_d7.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PMChartHomog
import Definitions.hex_11.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PMChartDehomog
import Definitions.hex_6f.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNefAddBlock
import Definitions.hex_e1.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ProjContract
import Definitions.hex_73.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBlockRatioAlg
import Definitions.hex_14.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProjectionFormulaDegree
import Definitions.hex_f4.hex_a0.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsCurvePoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo PositivityTheory.HtPt GroundTheory.Heights₂.Heights
open GroundTheory.Heights₂.Heights.CoordinateConeArithVar
open LevelTowerAlt
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] (p : ℕ) [Fact p.Prime]

theorem LevelTowerAlt.dim_le {L : Type} [Field L] [Algebra (ZMod p) L] (hL : Algebra.trdeg (ZMod p) L ≤ 1) (w : (Σ k, J k) → L) :
    (C (p : ℤ) : MRing J) ∈ mCoordIdeal w ∧ ∃ m : ℕ, m ≤ 1 + Fintype.card K ∧
      ringKrullDim (NumbersDVR.MRing J (ZMod p) ⧸ (mCoordIdeal w).map (Bridge.GeoNum.red p)) = m := by sorry

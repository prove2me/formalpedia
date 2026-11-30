-- Prove2me | Theorems.hex_b9.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CurvePointsFinite_charZero_fractionRing_07772913e5eb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CurvePointsFinite_charZero_fractionRing_07772913e5eb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:14:26.576038+00:00
-- url     : https://prove2.me/theorems/b9c8ff1c-4f5e-5c43-912f-33aee67f92f7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Curve Points Finite char Zero fraction Ring 07772913e5eb: P2 M Ground Theory Heights  Heights Hilbert Samuel Curve Points Finite char Zero fraction R
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Curve Points Finite char Zero fraction Ring 07772913e5eb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Curve Points Finite char Zero fraction Ring 07772913e5eb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PCurvePointsFinite.lean#L69-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PCurvePointsFinite.lean#L69-L77

import Mathlib
import Definitions.hex_18.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCurvePointsFinite
import Definitions.hex_61.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCoordCurveDegree
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_f3.hex_bf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqSumMultihomogeneousComponents
import Definitions.hex_db.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurvePointsFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
open GroundTheory.Heights₂.Heights.HilbertSamuel.CurvePointsFinite
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CurvePointsFinite_charZero_fractionRing_07772913e5eb (W : Ideal (MRing ι)) [W.IsPrime] (hH : IsHorizontal W) :
    CharZero (FractionRing (MRing ι ⧸ W)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CurvePointsFinite».«charZero_fractionRing» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CurvePointsFinite_charZero_fractionRing_07772913e5eb

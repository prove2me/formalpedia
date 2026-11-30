-- Prove2me | Theorems.hex_54.hex_19.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CurvePointsFinite_aeval_genericPt_e9c63e45c4fd
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CurvePointsFinite_aeval_genericPt_e9c63e45c4fd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:20:24.958253+00:00
-- url     : https://prove2.me/theorems/54192b5a-0b80-5306-9e00-1732db5bfa54
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Curve Points Finite aeval generic Pt e9c63e45c4fd: P2 M Ground Theory Heights  Heights Hilbert Samuel Curve Points Finite aeval generic Pt e9c63e45c4
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Curve Points Finite aeval generic Pt e9c63e45c4fd construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Curve Points Finite aeval generic Pt e9c63e45c4fd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PCurvePointsFinite.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PCurvePointsFinite.lean#L30-L35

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CurvePointsFinite_aeval_genericPt_e9c63e45c4fd (W : Ideal (MRing ι)) [W.IsPrime] (f : MRing ι) :
    aeval (genericPt W) f = algebraMap (MRing ι ⧸ W) _ (Ideal.Quotient.mk W f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CurvePointsFinite».«aeval_genericPt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CurvePointsFinite_aeval_genericPt_e9c63e45c4fd

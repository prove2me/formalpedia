-- Prove2me | Theorems.hex_bf.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibN_MdiscPoly_linear_form_add_eq_sum
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FibN.MdiscPoly.linear_form_add_eq_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:27:53.304686+00:00
-- url     : https://prove2.me/theorems/bf1404b3-1b0e-57cc-89e2-265c0b6f3a45
-- title:
--   Mdisc Poly: linear form add eq sum
-- statement:
--   The Mdisc Poly construction uses the linear form add eq sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedDiscriminantLinearFunctional.lean#L37-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedDiscriminantLinearFunctional.lean#L37-L44

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_e2.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreFubini
import Definitions.hex_d0.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SphereMeasureStereographicIntegralStatement
import Definitions.hex_35.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_XiPotentialHessianDecompositionStatement
import Definitions.hex_8b.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDiscriminantCofactorExpansionStatement
import Definitions.hex_89.hex_54.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_EvalW
import Definitions.hex_86.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDiscriminantLinearFunctional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open GlobalTheory.CompanionTheory.Ar.PB.FibN ReciprocityTheory.ChartRestriction.G.AI GroundTheory.Heights₂.Heights.Inter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.FibN GlobalTheory.CompanionTheory.Ar.PB.FibN.MdiscPoly
noncomputable section

theorem GlobalTheory.CompanionTheory.Ar.PB.FibN.MdiscPoly.linear_form_add_eq_sum (n : Fin 3 → ℝ) (v : ℝ) :
    lin4 n + C v * X none =
      ∑ j : Option (Fin 3), C (Option.elim j v n) * (X j : MvPolynomial (Option (Fin 3)) ℝ) := by sorry

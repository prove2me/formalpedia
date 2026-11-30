-- Prove2me | Theorems.hex_7a.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_PB_FibN_MdiscPoly_prod_X_eq_monomial
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FibN.MdiscPoly.prod_X_eq_monomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:27:53.825138+00:00
-- url     : https://prove2.me/theorems/7aac8e0c-8201-55a0-8a3f-90bfd768edd4
-- title:
--   Mdisc Poly: prod X eq monomial
-- statement:
--   The Mdisc Poly construction uses the prod X eq monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedDiscriminantLinearFunctional.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MixedDiscriminantLinearFunctional.lean#L32-L35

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

theorem GlobalTheory.CompanionTheory.Ar.PB.FibN.MdiscPoly.prod_X_eq_monomial {d : ℕ} (τ : Fin d → Option (Fin 3)) :
    (∏ t, (X (τ t) : MvPolynomial (Option (Fin 3)) ℝ)) =
      monomial (∑ t, Finsupp.single (τ t) (1 : ℕ)) 1 := by sorry

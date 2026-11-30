-- Prove2me | Theorems.hex_9a.hex_6e.Thm_PositivityTheory_Xgp_per_cell_inv_an
-- name    : PositivityTheory.Xgp.per_cell.inv_an
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:53:18.648616+00:00
-- url     : https://prove2.me/theorems/9a6e4edf-dde1-45b4-a7f6-4b16afb7a4a3
-- title:
--   per cell: inv an
-- statement:
--   The per cell construction uses the inv an property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XPerCell.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XPerCell.lean#L13-L29

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_cell

theorem PositivityTheory.Xgp.per_cell.inv_an {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (F : E → E) (a : E)
    (L : E →L[ℂ] E) (hF : AnalyticAt ℂ F a) (hL : HasFDerivAt F L a) (hi : Function.Injective L) :
    ∃ ψ : E → E, AnalyticAt ℂ ψ (F a) ∧ ψ (F a) = a ∧ (∀ᶠ y in 𝓝 (F a), F (ψ y) = y) ∧
      ∀ w, L (fderiv ℂ ψ (F a) w) = w := by sorry

-- Prove2me | Theorems.hex_57.hex_53.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Cusp_add_ofFun___4a2f40ca5266
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Cusp_add_ofFun___4a2f40ca5266
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:32:16.375497+00:00
-- url     : https://prove2.me/theorems/57532022-2f26-43cf-b591-a462ed42f7f6
-- title:
--   P2 M Global Theory Companion Theory Ar Cusp add of Fun   4a2f40ca5266: P2 M Global Theory Companion Theory Ar Cusp add of Fun   4a2f40ca5266
-- statement:
--   The P2 M Global Theory Companion Theory Ar Cusp add of Fun   4a2f40ca5266 construction uses the P2 M Global Theory Companion Theory Ar Cusp add of Fun   4a2f40ca5266 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedHodgeHeightLimit.lean#L89-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RegularizedHodgeHeightLimit.lean#L89-L90

import Mathlib
import Definitions.hex_45.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PositionPot
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_c6.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedIntegralModelFormulaStatement
import Definitions.hex_4c.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularChartDataPropertiesStatement
import Definitions.hex_d8.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PNbarLeviChartReg
import Definitions.hex_46.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedHodgeHeightLimit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M
variable {X : Type} [TopologicalSpace X] {e : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_Cusp_add_ofFun___4a2f40ca5266 (P : LocPot X) (u : X → ℝ) (x y : X) :
    (P + LocPot.ofFun u).φ x y = P.φ x y + u y := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Cusp».«add_ofFun_φ» := P2M_GlobalTheory_CompanionTheory_Ar_Cusp_add_ofFun___4a2f40ca5266

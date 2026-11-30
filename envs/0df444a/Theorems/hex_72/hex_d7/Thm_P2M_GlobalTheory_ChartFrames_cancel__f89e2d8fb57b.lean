-- Prove2me | Theorems.hex_72.hex_d7.Thm_P2M_GlobalTheory_ChartFrames_cancel__f89e2d8fb57b
-- name    : P2M_GlobalTheory_ChartFrames_cancel__f89e2d8fb57b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:28:09.0948+00:00
-- url     : https://prove2.me/theorems/72d7ba60-f4cb-589a-b50b-0b6bbd8b3f8e
-- title:
--   P2 M Global Theory Chart Frames cancel  f89e2d8fb57b: P2 M Global Theory Chart Frames cancel  f89e2d8fb57b
-- statement:
--   The P2 M Global Theory Chart Frames cancel  f89e2d8fb57b construction uses the P2 M Global Theory Chart Frames cancel  f89e2d8fb57b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFramesCubeDefectAlongChartOverRing.lean#L86-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFramesCubeDefectAlongChartOverRing.lean#L86-L87

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_3b.hex_18.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBFr
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_1a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsGenLiftOfIsNilpotent
import Definitions.hex_93.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsFramesCubeDefectAlongChartOverRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermB
noncomputable section
open GlobalTheory GlobalTheory.ChartFrames
variable {S Ix : Type} [CommRing S]
variable (d : ℕ)

theorem P2M_GlobalTheory_ChartFrames_cancel__f89e2d8fb57b {U : Type} [CommGroup U] (a b : U) : a * a⁻¹ * b⁻¹ * b = 1 := by sorry

alias «GlobalTheory».«ChartFrames».«cancel₁» := P2M_GlobalTheory_ChartFrames_cancel__f89e2d8fb57b

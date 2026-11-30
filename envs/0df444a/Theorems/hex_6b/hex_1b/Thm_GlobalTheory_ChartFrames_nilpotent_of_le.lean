-- Prove2me | Theorems.hex_6b.hex_1b.Thm_GlobalTheory_ChartFrames_nilpotent_of_le
-- name    : GlobalTheory.ChartFrames.nilpotent_of_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:48:19.429408+00:00
-- url     : https://prove2.me/theorems/6b1bea7b-eb30-4618-8d8f-989e142fec59
-- title:
--   Chart Frames: nilpotent of le
-- statement:
--   The Chart Frames construction uses the nilpotent of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFramesCubeDefectAlongChartOverRing.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsFramesCubeDefectAlongChartOverRing.lean#L23-L31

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

theorem GlobalTheory.ChartFrames.nilpotent_of_le (m : ℕ) (I : Ideal (Jet S Ix m))
    (h : ∀ p : MvPolynomial Ix S, Ideal.Quotient.mk _ p ∈ I → p ∈ orig S Ix) : IsNilpotent I := by sorry

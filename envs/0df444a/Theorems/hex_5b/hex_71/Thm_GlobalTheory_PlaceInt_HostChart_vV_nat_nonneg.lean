-- Prove2me | Theorems.hex_5b.hex_71.Thm_GlobalTheory_PlaceInt_HostChart_vV_nat_nonneg
-- name    : GlobalTheory.PlaceInt.HostChart.vV_nat_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:23:52.692408+00:00
-- url     : https://prove2.me/theorems/5b711f3e-9790-5b70-8901-e2dc64588755
-- title:
--   Host Chart: v V nat nonneg
-- statement:
--   The Host Chart construction uses the v V nat nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/HarmonicValuationLowerBoundHostFieldAllPlaces.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/HarmonicValuationLowerBoundHostFieldAllPlaces.lean#L19-L28

import Mathlib
import Definitions.hex_d4.hex_85.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_SlopeTestRemainingChoices
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_0c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueBoundIntegralChartRamifiedStatement
import Definitions.hex_3a.hex_69.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueIntegralOfUnitDiscriminantStatement
import Definitions.hex_ce.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HostFieldGaloisDegreeDiscrConjMovesPrimesStatement
import Definitions.hex_e7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValuationLowerBoundHostFieldAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open Formalism.BasicNotions Formalism.MainNotions IsDedekindDomain
open GlobalTheory GlobalTheory.PlaceInt GlobalTheory.PlaceInt.HostChart

theorem GlobalTheory.PlaceInt.HostChart.vV_nat_nonneg (T : CDVR) (p : ℕ) : 0 ≤ vV T.V (p : T.Fr) := by sorry

-- Prove2me | Theorems.hex_63.hex_a5.Thm_GlobalTheory_ChernCalc_chernAt_newton
-- name    : GlobalTheory.ChernCalc.chernAt_newton
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:21:15.62667+00:00
-- url     : https://prove2.me/theorems/63a5548c-3d47-51c2-9314-30d90c00a9be
-- title:
--   Chern Calc: chern At newton
-- statement:
--   The Chern Calc construction uses the chern At newton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFormNewtonIdentitiesCurvaturePowerSums.lean#L27-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernFormNewtonIdentitiesCurvaturePowerSums.lean#L27-L52

import Mathlib
import Definitions.hex_a8.hex_ea.Def_GroundTheory_GlobalFields_Artin_LogCharpoly
import Definitions.hex_71.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsMetricFrOfIsMetricOn
import Definitions.hex_12.hex_9a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ChernDegreeComplex_0a34cd117852e841
import Definitions.hex_6f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormNewtonIdentitiesCurvaturePowerSums
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MvPolynomial MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.FlagBundle GlobalTheory.HermFrame GlobalTheory.GoodMetric GlobalTheory.CxForm GlobalTheory.LineForm GlobalTheory.ChernCalc
open scoped Matrix ContDiff ComplexOrder
set_option autoImplicit false
open GlobalTheory GlobalTheory.ChernCalc

theorem GlobalTheory.ChernCalc.chernAt_newton (n : ℕ) (r : Type) [Fintype r] [DecidableEq r] (G : V n → Matrix r r ℂ) (v : V n) :
    chernAt G v 0 = 1 ∧ ∀ j : ℕ, (j : ℂ) • chernAt G v j =
      -∑ i ∈ Finset.range j, (-kappa) ^ (i + 1) • (powAt G v (i + 1) * chernAt G v (j - 1 - i)) := by sorry

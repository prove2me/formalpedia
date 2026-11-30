-- Prove2me | Theorems.hex_94.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_Giv_graphSecondForm_single
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.graphSecondForm_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:59:21.065426+00:00
-- url     : https://prove2.me/theorems/949dfb25-4655-55db-b093-27b18e572152
-- title:
--   Giv: graph Second Form single
-- statement:
--   The Giv construction uses the graph Second Form single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalChart.lean#L233-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/DualStackedExceptionalChart.lean#L233-L235

import Mathlib
import Definitions.hex_df.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChartParts
import Definitions.hex_48.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcChart
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_9a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
open GroundTheory.Heights₂.Heights.StackedExceptionalChart GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
noncomputable section
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {F F' : HermLattice K i}

theorem GlobalTheory.CompanionTheory.Ar.Giv.graphSecondForm_single (t : T) : graphSecondForm (Pi.single t 1) = graphSecond t := by sorry

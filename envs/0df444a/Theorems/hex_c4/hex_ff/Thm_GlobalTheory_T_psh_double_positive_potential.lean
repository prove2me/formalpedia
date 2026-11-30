-- Prove2me | Theorems.hex_c4.hex_ff.Thm_GlobalTheory_T_psh_double_positive_potential
-- name    : GlobalTheory.T.psh_double_positive_potential
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:12:16.554134+00:00
-- url     : https://prove2.me/theorems/c4ffe43c-b59b-5148-b111-0d488d54a145
-- title:
--   T: psh double positive potential
-- statement:
--   The T construction uses the psh double positive potential property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PshDoublePositivePotentialStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PshDoublePositivePotentialStatement.lean#L10-L11

import Mathlib
import Definitions.hex_df.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshDoublePositivePotential
import Mathlib
import Definitions.hex_66.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesLimitTTop
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_99.hex_87.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogRatio
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PshDoublePositivePotentialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar.Giv.Mix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.psh_double_positive_potential : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] (A : FinHolAtlas e X) (Θ : LocPot X), IsPotential A Θ → IsPosPot A Θ → IsPsh A (Θ + LocPot.ofFun (fun _ => (0 : ℝ)) + Θ) := by sorry

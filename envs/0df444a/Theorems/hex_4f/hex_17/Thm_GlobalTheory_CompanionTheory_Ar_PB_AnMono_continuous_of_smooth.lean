-- Prove2me | Theorems.hex_4f.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_PB_AnMono_continuous_of_smooth
-- name    : GlobalTheory.CompanionTheory.Ar.PB.AnMono.continuous_of_smooth
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:45:14.72422+00:00
-- url     : https://prove2.me/theorems/4f179f3b-6c0f-4eb8-b1bc-bbe74874a22b
-- title:
--   An Mono: continuous of smooth
-- statement:
--   The An Mono construction uses the continuous of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SingularWeightMonotoneRegularization.lean#L103-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/SingularWeightMonotoneRegularization.lean#L103-L118

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_09.hex_53.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LoglogQuotNonneg
import Definitions.hex_fa.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularWeightMonotoneRegularization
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GlobalTheory.CompanionTheory.Ar.PB.AnMono
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.CompanionTheory.Ar.PB.AnMono.continuous_of_smooth (A : FinHolAtlas e X) (u : X → ℝ) (h : A.Smooth u) : Continuous u := by sorry

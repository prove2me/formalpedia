-- Prove2me | Theorems.hex_86.hex_51.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_Same_scal_eq
-- name    : GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same.scal_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:46:30.106801+00:00
-- url     : https://prove2.me/theorems/865140a3-207e-552c-8d57-e5f2d7c431e4
-- title:
--   Same: scal eq
-- statement:
--   The Same construction uses the scal eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentOrbitComparison.lean#L292-L300
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagAdjacentOrbitComparison.lean#L292-L300

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_f9.hex_11.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsFibreChartIff
import Definitions.hex_32.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTwoFramesComparison
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_3b.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryTwistMinorOtherStepsStatement
import Definitions.hex_42.hex_20.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ElementaryTwistMinorScalarStatement
import Definitions.hex_20.hex_89.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockTriangularOfProportionalMinorsStatement
import Definitions.hex_97.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagAdjacentOrbitComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same
variable {N j : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.Same.scal_eq (hj : j ≤ N) (i : Fin N) {h B : Matrix (Fin N) (Fin N) ℂ} (hd : h.det ≠ 0) (hB : IsBlockDiag j B)
    (hBt : B.BlockTriangular id) {c : ℂ}
    (e : ∀ I, minorIJ (h * B) I (stepCols N j i) = c * minorIJ h I (stepCols N j i)) :
    c = ∏ x ∈ stepCols N j i, B x x := by sorry

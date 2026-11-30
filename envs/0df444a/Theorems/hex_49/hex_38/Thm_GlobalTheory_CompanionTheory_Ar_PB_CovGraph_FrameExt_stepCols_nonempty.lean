-- Prove2me | Theorems.hex_49.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_FrameExt_stepCols_nonempty
-- name    : GlobalTheory.CompanionTheory.Ar.PB.CovGraph.FrameExt.stepCols_nonempty
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:53:37.855132+00:00
-- url     : https://prove2.me/theorems/4938d55c-0046-5461-aca2-9fc79c4bb158
-- title:
--   Frame Ext: step Cols nonempty
-- statement:
--   The Frame Ext construction uses the step Cols nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BlockMinorSumFrameIdentity.lean#L96-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BlockMinorSumFrameIdentity.lean#L96-L108

import Mathlib
import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_c4.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMinorSumFrameIdentity
import Theorems.hex_b5.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_PB_CPts_stepCols_nonempty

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
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovGraph.FrameExt
variable {R : Type} [CommRing R] {S : Type} [CommRing S] {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.CovGraph.FrameExt.stepCols_nonempty (j : ℕ) (hj : j ≤ N) (i : Fin N) (hp : IsProperStep N j i) :
    stepCols N j i ≠ ∅ := by sorry

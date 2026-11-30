-- Prove2me | Theorems.hex_c8.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_minor_stepCols_gt
-- name    : GlobalTheory.CompanionTheory.Ar.PB.StepBlock.minor_stepCols_gt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:59:16.291935+00:00
-- url     : https://prove2.me/theorems/c834db8f-70b1-5f59-bcc5-76fc78c8ca92
-- title:
--   Step Block: minor step Cols gt
-- statement:
--   The Step Block construction uses the minor step Cols gt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagPotentialBlockDecomposition.lean#L130-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagPotentialBlockDecomposition.lean#L130-L133

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialBlockDecomposition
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.StepBlock
variable {N : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.PB.StepBlock.minor_stepCols_gt {j : ℕ} (i : Fin N) (c : ¬ (i : ℕ) + 1 ≤ j) (T : Matrix (Fin N) (Fin N) ℂ) :
    minorIJ T (stepCols N j i) (stepCols N j i) = sd T (Lt ((i : ℕ) + 1 - j)) := by sorry

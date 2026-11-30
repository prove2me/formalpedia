-- Prove2me | Theorems.hex_a6.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_PB_StepBlock_inFlagDomain_mul
-- name    : GlobalTheory.CompanionTheory.Ar.PB.StepBlock.inFlagDomain_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:59:20.574138+00:00
-- url     : https://prove2.me/theorems/a6f8cbad-b93d-5f18-b23f-50f2c325e6e7
-- title:
--   Step Block: in Flag Domain mul
-- statement:
--   The Step Block construction uses the in Flag Domain mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagPotentialBlockDecomposition.lean#L149-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagPotentialBlockDecomposition.lean#L149-L175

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

theorem GlobalTheory.CompanionTheory.Ar.PB.StepBlock.inFlagDomain_mul {j : ℕ} {Pi h : Matrix (Fin N) (Fin N) ℂ} (hP : InFlagDomain N j Pi)
    (hh : IsBlockDiag j h) (hd : h.det ≠ 0) : InFlagDomain N j (Pi * h) := by sorry

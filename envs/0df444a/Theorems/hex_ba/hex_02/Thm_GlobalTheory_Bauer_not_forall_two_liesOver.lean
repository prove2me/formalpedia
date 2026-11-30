-- Prove2me | Theorems.hex_ba.hex_02.Thm_GlobalTheory_Bauer_not_forall_two_liesOver
-- name    : GlobalTheory.Bauer.not_forall_two_liesOver
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:39:16.188471+00:00
-- url     : https://prove2.me/theorems/ba02b4e2-33e7-51c6-a839-5d562ddf4e9a
-- title:
--   Bauer: not forall two lies Over
-- statement:
--   The Bauer construction uses the not forall two lies Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LeOfFiniteSplitNotSplitBauer.lean#L19-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LeOfFiniteSplitNotSplitBauer.lean#L19-L94

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_10.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NumberFieldPrimeZetaSumAddLogIsBigO
import Definitions.hex_83.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableInvAbsNormPrimesOfNotPrimeNorm
import Definitions.hex_46.hex_05.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LeOfFiniteSplitNotSplitBauer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open Filter Topology Asymptotics
open scoped Pointwise
open GlobalTheory GlobalTheory.Bauer

theorem GlobalTheory.Bauer.not_forall_two_liesOver (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : Summable fun v : S => ((Ideal.absNorm v.1.asIdeal : ℕ) : ℝ)⁻¹) :
    ¬ ∀ v : HeightOneSpectrum (𝓞 K), v ∉ S → ∃ P P' : HeightOneSpectrum (𝓞 M), P ≠ P' ∧
      P.asIdeal.LiesOver v.asIdeal ∧ P'.asIdeal.LiesOver v.asIdeal ∧
      Ideal.absNorm P.asIdeal = Ideal.absNorm v.asIdeal ∧
      Ideal.absNorm P'.asIdeal = Ideal.absNorm v.asIdeal := by sorry

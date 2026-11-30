-- Prove2me | Theorems.hex_5b.hex_d2.Thm_GlobalTheory_Bauer_ncard_eq_finrank_iff
-- name    : GlobalTheory.Bauer.ncard_eq_finrank_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:45:45.149768+00:00
-- url     : https://prove2.me/theorems/5bd2d90b-7a8e-4ece-a408-587a1979b9be
-- title:
--   Bauer: ncard eq finrank iff
-- statement:
--   The Bauer construction uses the ncard eq finrank iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LeOfFiniteSplitNotSplitBauer.lean#L167-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/LeOfFiniteSplitNotSplitBauer.lean#L167-L185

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

theorem GlobalTheory.Bauer.ncard_eq_finrank_iff (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] (v : HeightOneSpectrum (𝓞 K)) :
    (v.asIdeal.primesOver (𝓞 M)).ncard = Module.finrank K M ↔
      ∀ Q ∈ v.asIdeal.primesOver (𝓞 M), Q.ramificationIdx (𝓞 K) * Q.inertiaDeg (𝓞 K) = 1 := by sorry

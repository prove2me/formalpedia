-- Prove2me | Theorems.hex_94.hex_fe.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_sum_add_single_5ce9f14f16ff
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_sum_add_single_5ce9f14f16ff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:07:35.223422+00:00
-- url     : https://prove2.me/theorems/94fe4f46-4619-5d4a-a1f3-617d97b4c0bd
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay sum add single 5ce9f14f16ff: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay sum add single 5ce9f14f16
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay sum add single 5ce9f14f16ff construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Diff Decay sum add single 5ce9f14f16ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniValuesNegativeIntegersRational.lean#L48-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ShintaniValuesNegativeIntegersRational.lean#L48-L50

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_0b.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesDerivativeGrowthBoundStatement
import Definitions.hex_c3.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesRealDerivativeFormulaStatement
import Definitions.hex_cd.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ShintaniValuesNegativeIntegersRational
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.DiffDecay

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_sum_add_single_5ce9f14f16ff {ι : Type} [Fintype ι] [DecidableEq ι] (β : ι → ℕ) (j : ι) :
    ∑ i, (((β + Pi.single j 1 : ι → ℕ) i : ℕ) : ℤ) = ∑ i, (β i : ℤ) + 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«DiffDecay».«sum_add_single» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_DiffDecay_sum_add_single_5ce9f14f16ff

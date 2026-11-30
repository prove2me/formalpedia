-- Prove2me | Theorems.hex_a7.hex_15.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_DL_replicate_succ_1546f7d15617
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_DL_replicate_succ_1546f7d15617
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:07:27.688342+00:00
-- url     : https://prove2.me/theorems/a715c08a-1315-5215-8cc4-f4a4ddffc3a9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var DL replicate succ 1546f7d15617: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var DL replicate succ 1546f7d156
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var DL replicate succ 1546f7d15617 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var DL replicate succ 1546f7d15617 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDifferentiableLeftStrip.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDifferentiableLeftStrip.lean#L59-L61

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_dd.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelSummationByPartsWeights
import Definitions.hex_2b.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummationOperatorsBoundedGood
import Definitions.hex_6e.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummationOperatorsPreserveOtherIndex
import Definitions.hex_2b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDifferenceSummable
import Definitions.hex_22.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConeSeriesDifferentiableLeftStrip
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.OneVar

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_DL_replicate_succ_1546f7d15617 {r : ℕ} (i : Fin r) (c : ℕ) (g : (Fin r → ℕ) → ℂ) :
    DL (List.replicate (c + 1) i) g = fd i (DL (List.replicate c i) g) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«OneVar».«DL_replicate_succ» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_DL_replicate_succ_1546f7d15617

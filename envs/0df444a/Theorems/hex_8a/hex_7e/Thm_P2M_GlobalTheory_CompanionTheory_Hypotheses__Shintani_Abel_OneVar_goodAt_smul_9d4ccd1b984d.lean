-- Prove2me | Theorems.hex_8a.hex_7e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_goodAt_smul_9d4ccd1b984d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_goodAt_smul_9d4ccd1b984d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:09:37.569035+00:00
-- url     : https://prove2.me/theorems/8a7ea6ee-e53a-5ea1-b29c-bb7efcbacb94
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var good At smul 9d4ccd1b984d: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var good At smul 9d4ccd1b984d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var good At smul 9d4ccd1b984d construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var good At smul 9d4ccd1b984d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDifferentiableLeftStrip.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDifferentiableLeftStrip.lean#L18-L21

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_goodAt_smul_9d4ccd1b984d {r l : ℕ} {k : Fin r} {v : (Fin r → ℕ) → ℚ} (s : ℚ) (h : GoodAt l k v) :
    GoodAt l k (fun m => s * v m) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«OneVar».«goodAt_smul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_goodAt_smul_9d4ccd1b984d

-- Prove2me | Theorems.hex_cd.hex_24.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_iterate_supp_other_63c6ab563e6d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_iterate_supp_other_63c6ab563e6d
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:14:02.883312+00:00
-- url     : https://prove2.me/theorems/cd24f462-f149-53a4-be16-a210fa9cff3d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var iterate supp other 63c6ab563e6d: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var iterate supp other 63c6ab56
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var iterate supp other 63c6ab563e6d construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var iterate supp other 63c6ab563e6d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDifferentiableLeftStrip.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDifferentiableLeftStrip.lean#L51-L57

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_iterate_supp_other_63c6ab563e6d {r l : ℕ} {i k : Fin r} {v : (Fin r → ℕ) → ℚ} (hk : k ≠ i)
    (hs : ∀ m, m k ≠ 0 → v m = 0) (c : ℕ) : ∀ m, m k ≠ 0 → (Aop l i)^[c] v m = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«OneVar».«iterate_supp_other» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_iterate_supp_other_63c6ab563e6d

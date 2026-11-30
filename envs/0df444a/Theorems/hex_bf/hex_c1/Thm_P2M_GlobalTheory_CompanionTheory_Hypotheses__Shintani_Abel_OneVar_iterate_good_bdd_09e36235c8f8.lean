-- Prove2me | Theorems.hex_bf.hex_c1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_iterate_good_bdd_09e36235c8f8
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_iterate_good_bdd_09e36235c8f8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:20:13.004082+00:00
-- url     : https://prove2.me/theorems/bfc15eb6-d679-5927-b4ca-a48c35c426b9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var iterate good bdd 09e36235c8f8: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var iterate good bdd 09e36235c8f8
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var iterate good bdd 09e36235c8f8 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel One Var iterate good bdd 09e36235c8f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDifferentiableLeftStrip.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ConeSeriesDifferentiableLeftStrip.lean#L33-L41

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_iterate_good_bdd_09e36235c8f8 {r l : ℕ} {i : Fin r} {v : (Fin r → ℕ) → ℚ} (hl : 0 < l)
    (hg : GoodAt l i v) (hb : BddW v) (c : ℕ) :
    GoodAt l i ((Aop l i)^[c] v) ∧ BddW ((Aop l i)^[c] v) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«OneVar».«iterate_good_bdd» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OneVar_iterate_good_bdd_09e36235c8f8

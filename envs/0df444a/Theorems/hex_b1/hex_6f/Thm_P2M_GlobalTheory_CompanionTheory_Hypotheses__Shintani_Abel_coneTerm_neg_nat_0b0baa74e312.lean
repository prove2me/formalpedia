-- Prove2me | Theorems.hex_b1.hex_6f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_coneTerm_neg_nat_0b0baa74e312
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_coneTerm_neg_nat_0b0baa74e312
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:47:58.655592+00:00
-- url     : https://prove2.me/theorems/b16ffe88-b187-5bf6-906e-baf28b7fba10
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cone Term neg nat 0b0baa74e312: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cone Term neg nat 0b0baa74e312
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cone Term neg nat 0b0baa74e312 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cone Term neg nat 0b0baa74e312 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeSeriesSpecialValueRational.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeSeriesSpecialValueRational.lean#L28-L34

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_f1.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeSeriesSpecialValueRational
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_coneTerm_neg_nat_0b0baa74e312 {ι : Type} [Fintype ι] {r : ℕ} (a : ι → Fin r → ℝ) (b : ι → ℝ) (p : ℕ)
    (m : Fin r → ℕ) :
    coneTerm a b (-(p : ℂ)) m = ((∏ j, (b j + ∑ i, a j i * (m i : ℝ)) ^ p : ℝ) : ℂ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«coneTerm_neg_nat» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_coneTerm_neg_nat_0b0baa74e312

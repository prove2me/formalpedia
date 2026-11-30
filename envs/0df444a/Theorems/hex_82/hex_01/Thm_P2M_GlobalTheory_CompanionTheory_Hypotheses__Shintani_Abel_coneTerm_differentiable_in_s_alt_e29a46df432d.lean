-- Prove2me | Theorems.hex_82.hex_01.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_coneTerm_differentiable_in_s_alt_e29a46df432d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_coneTerm_differentiable_in_s_alt_e29a46df432d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:44.446594+00:00
-- url     : https://prove2.me/theorems/8201465e-6cc0-5257-a943-f1244f799daa
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cone Term differentiable in s alt e29a46df432d: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cone Term differentiable in
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cone Term differentiable in s alt e29a46df432d construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel cone Term differentiable in s alt e29a46df432d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HighDifferenceVanishesNegativeInteger.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HighDifferenceVanishesNegativeInteger.lean#L14-L23

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_76.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HighDifferenceVanishesNegativeInteger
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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_coneTerm_differentiable_in_s_alt_e29a46df432d {ι : Type} [Fintype ι] {r : ℕ} {a : ι → Fin r → ℝ} {b : ι → ℝ}
    (ha : ∀ j i, 0 < a j i) (hb : ∀ j, 0 < b j) (m : Fin r → ℕ) :
    Differentiable ℂ (fun s => coneTerm a b s m) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«coneTerm_differentiable_in_s_alt» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_coneTerm_differentiable_in_s_alt_e29a46df432d

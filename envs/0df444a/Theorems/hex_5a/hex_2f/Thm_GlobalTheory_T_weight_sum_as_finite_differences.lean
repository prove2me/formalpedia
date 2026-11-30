-- Prove2me | Theorems.hex_5a.hex_2f.Thm_GlobalTheory_T_weight_sum_as_finite_differences
-- name    : GlobalTheory.T.weight_sum_as_finite_differences
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:53:18.470438+00:00
-- url     : https://prove2.me/theorems/5a2f25d5-23d2-5632-ba08-eb8c7b5c38f7
-- title:
--   T: weight sum as finite differences
-- statement:
--   The T construction uses the weight sum as finite differences property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TendstoTailInfiniteProductOneStatement.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/TendstoTailInfiniteProductOneStatement.lean#L10-L14

import Mathlib
import Definitions.hex_be.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TendstoTailInfiniteProductOne
import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_02.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PeriodicWeightBoundedStatement
import Definitions.hex_43.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_TendstoTailInfiniteProductOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weight_sum_as_finite_differences : ∀ (r l N : ℕ) (w : (Fin r → ℕ) → ℚ), 0 < l → GoodWeight l w →
  ∃ (Q : Type) (_ : Fintype Q) (cs : Q → List (Fin r)) (u : Q → (Fin r → ℕ) → ℚ),
    (∀ q, BddW (u q)) ∧ (∀ q i, (cs q).count i = N ∨ ∀ m, m i ≠ 0 → u q m = 0) ∧
    ∀ g : (Fin r → ℕ) → ℂ, Summable g → ∑' m, (w m : ℂ) * g m = ∑ q, ∑' m, (u q m : ℂ) * DL (cs q) g m := by sorry

-- Prove2me | Theorems.hex_67.hex_e5.Thm_GlobalTheory_T_exists_finite_primes_over_prime_coprimality_equiv
-- name    : GlobalTheory.T.exists_finite_primes_over_prime_coprimality_equiv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T02:29:03.663879+00:00
-- url     : https://prove2.me/theorems/67e522b2-6b28-5a87-8c78-2af62c368969
-- title:
--   T: exists finite primes over prime coprimality equiv
-- statement:
--   The T construction uses the exists finite primes over prime coprimality equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinitePrimesOverPrimeCoprimalityEquivStatement.lean#L10-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinitePrimesOverPrimeCoprimalityEquivStatement.lean#L10-L13

import Mathlib
import Definitions.hex_d0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePrimesOverPrimeCoprimalityEquiv
import Mathlib
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_eb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateWideInd
import Definitions.hex_b1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePrimesOverPrimeCoprimalityEquivStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.IndefiniteRowSideFullHecke.ZetaValueIdeals GlobalTheory.ZetaDenom
open scoped nonZeroDivisors
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finite_primes_over_prime_coprimality_equiv : ∀ {F : Type} [Field F] [NumberField F] (l : ℕ), l.Prime →
    ∃ P : Finset (Ideal (𝓞 F)), (∀ 𝔭 ∈ P, 𝔭.IsMaximal ∧ 𝔭 ≠ ⊥ ∧ l ∣ Ideal.absNorm 𝔭) ∧
      ∀ I : Ideal (𝓞 F), CoprimeTo F (∏ 𝔭 ∈ P, 𝔭) I ↔ CoprimeTo F (Ideal.span {(l : 𝓞 F)}) I := by sorry

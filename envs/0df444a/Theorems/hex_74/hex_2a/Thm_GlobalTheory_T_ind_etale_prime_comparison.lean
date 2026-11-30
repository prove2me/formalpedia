-- Prove2me | Theorems.hex_74.hex_2a.Thm_GlobalTheory_T_ind_etale_prime_comparison
-- name    : GlobalTheory.T.ind_etale_prime_comparison
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:27:01.835876+00:00
-- url     : https://prove2.me/theorems/742a695d-1f5b-4653-95a1-dfa3f038e527
-- title:
--   T: ind etale prime comparison
-- statement:
--   The T construction uses the ind etale prime comparison property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndEtalePrimeComparison.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IndEtalePrimeComparison.lean#L5-L6

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndEtaleIncomparability
import Mathlib
import Definitions.hex_41.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndEtalePrimeComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ind_etale_prime_comparison : ∀ (B O : Type) [CommRing B] [CommRing O] [Algebra B O], (∃ (ι : Type) (_ : Preorder ι) (_ : IsDirected ι (· ≤ ·)) (_ : Nonempty ι) (Si : ι → Subalgebra B O), Monotone Si ∧ (∀ s : O, ∃ i, s ∈ Si i) ∧ ∀ i, ∃ (E : Type) (_ : CommRing E) (_ : Algebra B E) (_ : Algebra.Etale B E) (P : Ideal E) (_ : P.IsPrime), Nonempty (Localization.AtPrime P ≃ₐ[B] Si i)) → ∀ p p' : Ideal O, p.IsPrime → p'.IsPrime → p ≤ p' → p.comap (algebraMap B O) = p'.comap (algebraMap B O) → p = p' := by sorry

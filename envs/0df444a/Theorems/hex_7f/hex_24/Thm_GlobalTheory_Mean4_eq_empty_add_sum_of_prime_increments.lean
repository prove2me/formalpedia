-- Prove2me | Theorems.hex_7f.hex_24.Thm_GlobalTheory_Mean4_eq_empty_add_sum_of_prime_increments
-- name    : GlobalTheory.Mean4.eq_empty_add_sum_of_prime_increments
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:59:41.906622+00:00
-- url     : https://prove2.me/theorems/7f240e9e-9aca-56dc-a3e8-f1c566bc65e7
-- title:
--   Mean4: eq empty add sum of prime increments
-- statement:
--   The Mean4 construction uses the eq empty add sum of prime increments property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqEmptyAddSumOfPrimeIncrements.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqEmptyAddSumOfPrimeIncrements.lean#L10-L20

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_fd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqEmptyAddSumOfPrimeIncrements
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.eq_empty_add_sum_of_prime_increments (S : Finset ℕ → ℝ) (c : ℕ → ℝ)
    (h : ∀ (T : Finset ℕ) (p : ℕ), p.Prime → p ∉ T → (∀ q ∈ T, q.Prime) → S (insert p T) - S T = c p)
    (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) : S T = S ∅ + ∑ p ∈ T, c p := by sorry

-- Prove2me | Theorems.hex_88.hex_8d.Thm_UpperTheory_exists_root_subset_product_equation_of_henselian_reduction
-- name    : UpperTheory.exists_root_subset_product_equation_of_henselian_reduction
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:25:37.704801+00:00
-- url     : https://prove2.me/theorems/888db910-755a-5a52-87ff-f953c3c07706
-- title:
--   Upper Theory: exists root subset product equation of henselian reduction
-- statement:
--   The Upper Theory construction uses the exists root subset product equation of henselian reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsRootSubsetProductEquationOfHenselianReduct.lean#L85-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsRootSubsetProductEquationOfHenselianReduct.lean#L85-L189

import Mathlib
import Definitions.hex_93.hex_79.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsPolynomialEqMapEvalRootsOfPermInvariant
import Definitions.hex_7a.hex_8c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsRootSubsetProductEquationOfHenselianReduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial

theorem UpperTheory.exists_root_subset_product_equation_of_henselian_reduction :
    ∀ (A : Type) [CommRing A] (I : Ideal A) [HenselianRing A I] (g : A[X]) (n m N : ℕ), n + m = N → g.Monic → g.natDegree = N → g.map (Ideal.Quotient.mk I) = X ^ n * (X - 1) ^ m →
      ∃ (α : A) (c : Aˣ), α - 1 ∈ I ∧ ∀ (S : Type) [CommRing S] [Algebra A S] (x : Fin N → S), g.map (algebraMap A S) = ∏ i, (X - C (x i)) →
        ∏ J ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), (algebraMap A S α - ∏ i ∈ J, x i) = 0 ∧
        ∑ J ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), ∏ J' ∈ (Finset.powersetCard m (Finset.univ : Finset (Fin N))).erase J, (algebraMap A S α - ∏ i ∈ J', x i) = algebraMap A S c := by sorry

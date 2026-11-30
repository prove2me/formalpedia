-- Prove2me | Theorems.hex_ba.hex_be.Thm_UpperTheory_exists_monic_factor_of_root_subset_product_equation
-- name    : UpperTheory.exists_monic_factor_of_root_subset_product_equation
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:23:28.550061+00:00
-- url     : https://prove2.me/theorems/babea10b-3da8-4e40-aa88-b65c598fbb28
-- title:
--   Upper Theory: exists monic factor of root subset product equation
-- statement:
--   The Upper Theory construction uses the exists monic factor of root subset product equation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsMonicFactorOfRootSubsetProductEquation.lean#L193-L238
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CommutativeAlgebra/ExistsMonicFactorOfRootSubsetProductEquation.lean#L193-L238

import Mathlib
import Definitions.hex_93.hex_79.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsPolynomialEqMapEvalRootsOfPermInvariant
import Definitions.hex_fc.hex_3d.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsMonicFactorOfRootSubsetProductEquation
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

theorem UpperTheory.exists_monic_factor_of_root_subset_product_equation :
    ∀ (A : Type) [CommRing A] (g : A[X]) (n m N : ℕ), n + m = N → g.Monic → g.natDegree = N → ∀ (α : A) (c : Aˣ),
      (∀ (S : Type) [CommRing S] [Algebra A S] (x : Fin N → S), g.map (algebraMap A S) = ∏ i, (X - C (x i)) → ∏ J ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), (algebraMap A S α - ∏ i ∈ J, x i) = 0 ∧
        ∑ J ∈ Finset.powersetCard m (Finset.univ : Finset (Fin N)), ∏ J' ∈ (Finset.powersetCard m (Finset.univ : Finset (Fin N))).erase J, (algebraMap A S α - ∏ i ∈ J', x i) = algebraMap A S c) →
      ∃ P Q : A[X], P.Monic ∧ Q.Monic ∧ g = P * Q ∧ Q.natDegree ≤ m ∧ Q.coeff m = 1 ∧ Q.eval 0 = (-1) ^ m * α := by sorry

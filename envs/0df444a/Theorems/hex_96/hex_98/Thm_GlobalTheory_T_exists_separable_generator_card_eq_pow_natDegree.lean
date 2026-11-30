-- Prove2me | Theorems.hex_96.hex_98.Thm_GlobalTheory_T_exists_separable_generator_card_eq_pow_natDegree
-- name    : GlobalTheory.T.exists_separable_generator_card_eq_pow_natDegree
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:26:40.916683+00:00
-- url     : https://prove2.me/theorems/9698dd4e-5921-49d6-9d81-eb6aff7ea710
-- title:
--   T: exists separable generator card eq pow nat Degree
-- statement:
--   The T construction uses the exists separable generator card eq pow nat Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteFieldExistsGeneratorMinpolyStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FiniteFieldExistsGeneratorMinpolyStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b7.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFieldExistsGeneratorMinpoly
import Mathlib
import Definitions.hex_1a.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteFieldExistsGeneratorMinpolyStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_separable_generator_card_eq_pow_natDegree : ∀ (l : ℕ) [Fact l.Prime] (K : Type) [Field K] [Finite K] [Algebra (ZMod l) K], ∃ (a : K) (p : (ZMod l)[X]), p.Monic ∧ Irreducible p ∧ aeval a p = 0 ∧ aeval a (derivative p) ≠ 0 ∧ (∀ y : K, ∃ q : (ZMod l)[X], aeval a q = y) ∧ Nat.card K = l ^ p.natDegree := by sorry

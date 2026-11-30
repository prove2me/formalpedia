-- Prove2me | Theorems.hex_d6.hex_7f.Thm_GlobalTheory_T_exists_polynomialSubring_maximal_integral
-- name    : GlobalTheory.T.exists_polynomialSubring_maximal_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:18:56.056372+00:00
-- url     : https://prove2.me/theorems/d67f9bb5-12fa-426d-ab9e-f585b2476408
-- title:
--   T: exists polynomial Subring maximal integral
-- statement:
--   The T construction uses the exists polynomial Subring maximal integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPolynomialSubringMaximalIntegralStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPolynomialSubringMaximalIntegralStatement.lean#L7-L9

import Mathlib
import Definitions.hex_db.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPolynomialSubringMaximalIntegral
import Mathlib
import Definitions.hex_c7.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalMapMul
import Definitions.hex_15.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPolynomialSubringMaximalIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_polynomialSubring_maximal_integral : ∀ (k K : Type) [Field k] [Field K] (φ : k →+* K), ∃ (D : Subring K) (m₀ : Ideal D), φ.range ≤ D ∧ m₀.IsMaximal ∧
    (∀ r : D, ∃ c : k, ∃ h : φ c ∈ D, r - ⟨φ c, h⟩ ∈ m₀) ∧ ∀ x : K, ∃ d : D, d ≠ 0 ∧ IsIntegral D ((d : K) * x) := by sorry

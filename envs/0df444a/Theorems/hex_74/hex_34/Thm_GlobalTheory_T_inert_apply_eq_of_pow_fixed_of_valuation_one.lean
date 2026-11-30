-- Prove2me | Theorems.hex_74.hex_34.Thm_GlobalTheory_T_inert_apply_eq_of_pow_fixed_of_valuation_one
-- name    : GlobalTheory.T.inert_apply_eq_of_pow_fixed_of_valuation_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:04:29.102232+00:00
-- url     : https://prove2.me/theorems/743436cf-72b8-44c1-8b4d-c11637b86959
-- title:
--   T: inert apply eq of pow fixed of valuation one
-- statement:
--   The T construction uses the inert apply eq of pow fixed of valuation one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertFixesRootOfUnitRatioStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertFixesRootOfUnitRatioStatement.lean#L6-L8

import Mathlib
import Definitions.hex_46.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertFixesRootOfUnitRatio
import Definitions.hex_05.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFirstChernClassOfLineBundle
import Definitions.hex_4d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertFixesRootOfUnitRatioStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.NeedB Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.inert_apply_eq_of_pow_fixed_of_valuation_one : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] (B : ValuationSubring Ω) (g : Ω ≃ₐ[K] Ω) (N : ℕ) (c θ : Ω),
  0 < N → B.valuation (N : Ω) = 1 → Inert B g → g c = c → c ≠ 0 → g (θ ^ N) = θ ^ N → B.valuation (θ ^ N / c ^ N) = 1 → g θ = θ := by sorry

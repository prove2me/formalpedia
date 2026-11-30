-- Prove2me | Theorems.hex_ca.hex_52.Thm_GlobalTheory_T_eq_weights_of_traceEPowerHighestWeightValue_eq
-- name    : GlobalTheory.T.eq_weights_of_traceEPowerHighestWeightValue_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T02:23:04.187303+00:00
-- url     : https://prove2.me/theorems/ca5257d2-62c1-5655-9cef-57bcad449283
-- title:
--   T: eq weights of trace EPower Highest Weight Value eq
-- statement:
--   The T construction uses the eq weights of trace EPower Highest Weight Value eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqWeightsOfTraceEPowerHighestWeightValueEqStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EqWeightsOfTraceEPowerHighestWeightValueEqStatement.lean#L7-L8

import Mathlib
import Definitions.hex_10.hex_72.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqWeightsOfTraceEPowerHighestWeightValueEq
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_cd.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EqWeightsOfTraceEPowerHighestWeightValueEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_weights_of_traceEPowerHighestWeightValue_eq : ∀ (p : ℕ), p.Prime → ∀ (k : Type) [Field k] [CharP k p] (N : ℕ) (ν μ : Fin N → ℕ), Antitone ν → Antitone μ → (∀ h : 0 < N, ν ⟨N - 1, by omega⟩ = 0 ∧ μ ⟨0, h⟩ ≤ ν ⟨0, h⟩ ∧ ν ⟨0, h⟩ + (N - 1) ≤ p) → (∀ j, hcVal k (fun i => (μ i : k)) j = hcVal k (fun i => (ν i : k)) j) → μ = ν := by sorry

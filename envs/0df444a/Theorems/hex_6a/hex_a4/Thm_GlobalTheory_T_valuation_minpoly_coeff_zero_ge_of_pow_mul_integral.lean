-- Prove2me | Theorems.hex_6a.hex_a4.Thm_GlobalTheory_T_valuation_minpoly_coeff_zero_ge_of_pow_mul_integral
-- name    : GlobalTheory.T.valuation_minpoly_coeff_zero_ge_of_pow_mul_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:15:54.003532+00:00
-- url     : https://prove2.me/theorems/6aa4bcaf-6996-5008-a3fc-e2b46e6ead5c
-- title:
--   T: valuation minpoly coeff zero ge of pow mul integral
-- statement:
--   The T construction uses the valuation minpoly coeff zero ge of pow mul integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationMinpolyCoeffZeroGeOfPowMulIntegralStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ValuationMinpolyCoeffZeroGeOfPowMulIntegralStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e7.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationMinpolyCoeffZeroGeOfPowMulIntegral
import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_78.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationMinpolyCoeffZeroGeOfPowMulIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Polynomial IsDedekindDomain
open Formalism.DivisionValues (vw lw)
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.valuation_minpoly_coeff_zero_ge_of_pow_mul_integral : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (σ : K →+* ℂ) (β : ℂ) (p : K[X]) (l N : ℕ), GlobalTheory.FunObj.SqNum.IsMinPol σ β p → l.Prime → GlobalTheory.CMVal.IntAt l ((l : ℂ) ^ (N : ℤ) * β) → ∀ w : Formalism.PairingDivisionLocalBalance.Pl K, (l : 𝓞 K) ∈ w.asIdeal → -(((N * p.natDegree : ℕ) : ℤ) * vw w (l : K)) ≤ vw w (p.coeff 0) := by sorry

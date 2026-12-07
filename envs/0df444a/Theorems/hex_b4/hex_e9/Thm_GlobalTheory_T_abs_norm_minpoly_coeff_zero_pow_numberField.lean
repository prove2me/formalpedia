-- Prove2me | Theorems.hex_b4.hex_e9.Thm_GlobalTheory_T_abs_norm_minpoly_coeff_zero_pow_numberField
-- name    : GlobalTheory.T.abs_norm_minpoly_coeff_zero_pow_numberField
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:03:37.317646+00:00
-- url     : https://prove2.me/theorems/b4e94a21-7da9-57e4-8654-58de9fc2c6e5
-- title:
--   T: abs norm minpoly coeff zero pow number Field
-- statement:
--   The T construction uses the abs norm minpoly coeff zero pow number Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormMinpolyCoeffZeroPowNumberFieldStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsNormMinpolyCoeffZeroPowNumberFieldStatement.lean#L9-L10

import Mathlib
import Definitions.hex_db.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormMinpolyCoeffZeroPowNumberField
import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b1.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormMinpolyCoeffZeroPowNumberFieldStatement
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm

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

theorem GlobalTheory.T.abs_norm_minpoly_coeff_zero_pow_numberField : ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (β : ℂ) (p : K[X]), GlobalTheory.FunObj.SqNum.IsMinPol σ β p → IsAlgebraic ℚ β → |(Algebra.norm ℚ (p.coeff 0) : ℚ)| ^ (minpoly ℚ β).natDegree = |(minpoly ℚ β).coeff 0| ^ (p.natDegree * Module.finrank ℚ K) := by sorry

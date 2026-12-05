-- Prove2me | Theorems.hex_8f.hex_cb.Thm_GlobalTheory_T_lambda_quotient_char_mul_inv_eq_one
-- name    : GlobalTheory.T.lambda_quotient_char_mul_inv_eq_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:38:19.083482+00:00
-- url     : https://prove2.me/theorems/8fcbbf55-8b85-5e9b-8dd2-ae304eb47a5a
-- title:
--   T: lambda quotient char mul inv eq one
-- statement:
--   The T construction uses the lambda quotient char mul inv eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaQuotientCharMulInvEqOneStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LambdaQuotientCharMulInvEqOneStatement.lean#L7-L8

import Mathlib
import Definitions.hex_75.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOne
import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lambda_quotient_char_mul_inv_eq_one : ∀ (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ), q ≠ 0 → (q : 𝓞 E) ∈ P.asIdeal → ∀ (ξ : (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (kj n : ℕ), ∀ g ∈ LocE.JQ P q kj n 0, LocE.lamQB ξ kj n g.toLinearMap * LocE.lamQB ξ kj n (g⁻¹).toLinearMap = 1 := by sorry

-- Prove2me | Theorems.hex_81.hex_89.Thm_GlobalTheory_T_integral_of_expansionSum_eq_primePow_mul_isEval
-- name    : GlobalTheory.T.integral_of_expansionSum_eq_primePow_mul_isEval
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:23:31.285126+00:00
-- url     : https://prove2.me/theorems/81897dcc-278f-5bb8-a15c-184c2ac3d4de
-- title:
--   T: integral of expansion Sum eq prime Pow mul is Eval
-- statement:
--   The T construction uses the integral of expansion Sum eq prime Pow mul is Eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralOfExpansionSumEqPrimePowMulIsEvalStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegralOfExpansionSumEqPrimePowMulIsEvalStatement.lean#L10-L11

import Mathlib
import Definitions.hex_fa.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralOfExpansionSumEqPrimePowMulIsEval
import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraMapZpInjective
import Definitions.hex_77.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralOfExpansionSumEqPrimePowMulIsEvalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois GlobalTheory.GeoFix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_of_expansionSum_eq_primePow_mul_isEval : ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (O0 p) Ω], IsClo p Ω → ∀ (T : Tower p Ω) (n : ℕ) (ψ : O0 p →+* Ω), IsReb T n ψ → ∀ (d : ℕ) (e : Fin d → Ω) (a : Fin d → Lau p), (∀ t, IsInt p (e t) ∧ IsAlgZp p (e t)) → ∀ (v : ℕ) (o : Ω), IsInt p o → ∑ t, e t * ψ (algebraMap (Lau p) (O0 p) (a t)) = (p : Ω) ^ v * o → ∃ (c : ℤ → Ω) (x' : Ω), Ev ψ c o x' := by sorry

-- Prove2me | Theorems.hex_d4.hex_62.Thm_GlobalTheory_T_cartierDual_tangent_mod_eq_eval_additive
-- name    : GlobalTheory.T.cartierDual_tangent_mod_eq_eval_additive
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:24:53.232605+00:00
-- url     : https://prove2.me/theorems/d4627d30-5279-56e9-87c3-a3abfb25dcb6
-- title:
--   T: cartier Dual tangent mod eq eval additive
-- statement:
--   The T construction uses the cartier Dual tangent mod eq eval additive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualTangentModEqEvalAdditiveStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartierDualTangentModEqEvalAdditiveStatement.lean#L7-L8

import Mathlib
import Definitions.hex_57.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualTangentModEqEvalAdditive
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_93.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualTangentModEqEvalAdditiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cartierDual_tangent_mod_eq_eval_additive : ∀ (O A : Type) [CommRing O] [CommRing A] [Bialgebra O A] [Module.Finite O A] [Module.Projective O A] [Coalgebra.IsCocomm O A] (a : O) (u : Cot O (CartierDual O A) →ₗ[O] O ⧸ Ideal.span {a}), ∃ (b : A) (z : A ⊗[O] A), cobOne O A b = a • z ∧ ∀ φ : CartierDual O A, u (dUnit O φ) = Ideal.Quotient.mk _ (φ b) := by sorry

-- Prove2me | Theorems.hex_cb.hex_30.Thm_GlobalTheory_T_exists_finite_free_etale_lift_of_quotient_etale
-- name    : GlobalTheory.T.exists_finite_free_etale_lift_of_quotient_etale
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:58:14.223298+00:00
-- url     : https://prove2.me/theorems/cb30cd95-54e4-57d4-bcaa-1ca9f772e92c
-- title:
--   T: exists finite free etale lift of quotient etale
-- statement:
--   The T construction uses the exists finite free etale lift of quotient etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteFreeEtaleLiftStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteFreeEtaleLiftStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFreeEtaleLift
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_f3.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFreeEtaleLiftStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finite_free_etale_lift_of_quotient_etale : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R], IsAdicComplete (maximalIdeal R) R → ∀ f ∈ maximalIdeal R, ∀ (E : Type) [CommRing E] [Algebra (R ⧸ Ideal.span {f}) E] [Module.Finite (R ⧸ Ideal.span {f}) E] [Algebra.Etale (R ⧸ Ideal.span {f}) E], ∃ (B : Type) (_ : CommRing B) (_ : Algebra R B), Module.Finite R B ∧ Module.Free R B ∧ Algebra.Etale R B ∧ Nonempty ((B ⧸ (Ideal.span {f}).map (algebraMap R B)) ≃ₐ[R ⧸ Ideal.span {f}] E) := by sorry

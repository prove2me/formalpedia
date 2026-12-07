-- Prove2me | Theorems.hex_64.hex_85.Thm_P2M_GlobalTheory_T_descN_eq_X_pow_mul_iterate_derivative__d11c828ce74b
-- name    : P2M_GlobalTheory_T_descN_eq_X_pow_mul_iterate_derivative__d11c828ce74b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:15.803327+00:00
-- url     : https://prove2.me/theorems/6485006a-bfe2-52ae-a692-a30846a32ec5
-- title:
--   P2 M Global Theory T desc N eq X pow mul iterate derivative  d11c828ce74b: P2 M Global Theory T desc N eq X pow mul iterate derivative  d11c828ce74b
-- statement:
--   The P2 M Global Theory T desc N eq X pow mul iterate derivative  d11c828ce74b construction uses the P2 M Global Theory T desc N eq X pow mul iterate derivative  d11c828ce74b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DescNEqXPowMulIterateDerivativeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DescNEqXPowMulIterateDerivativeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_77.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescNEqXPowMulIterateDerivative
import Mathlib
import Definitions.hex_cc.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIterateDerivative
import Definitions.hex_b3.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DescNEqXPowMulIterateDerivativeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal Matrix
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_descN_eq_X_pow_mul_iterate_derivative__d11c828ce74b : ∀ (K : Type) [NormedField K] (p : ℕ) (f : K⟦X⟧), descN K p f = X ^ p * (⇑(derivative K))^[p] f := by sorry

alias «GlobalTheory».«T».«descN_eq_X_pow_mul_iterate_derivative'» := P2M_GlobalTheory_T_descN_eq_X_pow_mul_iterate_derivative__d11c828ce74b

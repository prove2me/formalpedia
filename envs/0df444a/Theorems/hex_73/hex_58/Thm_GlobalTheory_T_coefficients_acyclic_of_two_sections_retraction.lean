-- Prove2me | Theorems.hex_73.hex_58.Thm_GlobalTheory_T_coefficients_acyclic_of_two_sections_retraction
-- name    : GlobalTheory.T.coefficients_acyclic_of_two_sections_retraction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:06:29.803281+00:00
-- url     : https://prove2.me/theorems/735859ea-22fe-520a-bff6-37434103abfc
-- title:
--   T: coefficients acyclic of two sections retraction
-- statement:
--   The T construction uses the coefficients acyclic of two sections retraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefficientsAcyclicOfTwoSectionsRetractionStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoefficientsAcyclicOfTwoSectionsRetractionStatement.lean#L7-L8

import Mathlib
import Definitions.hex_34.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientsAcyclicOfTwoSectionsRetraction
import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_77.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoefficientsAcyclicOfTwoSectionsRetractionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coefficients_acyclic_of_two_sections_retraction : ∀ (C : Type 1) [Category.{0} C] (M : Coef C) (S : C ⥤ C) (u v : 𝟭 C ⟶ S) (r : ∀ T, M.obj (S.obj T) →+ M.obj T), (∀ (T T' : C) (φ : T ⟶ T') x, r T' (M.map (S.map φ) x) = M.map φ (r T x)) → (∀ T x, r T (M.map (u.app T) x) = 0) → (∀ T x, r T (M.map (v.app T) x) = x) → M.Ac0 ∧ M.Ac1 ∧ M.Ac2 := by sorry

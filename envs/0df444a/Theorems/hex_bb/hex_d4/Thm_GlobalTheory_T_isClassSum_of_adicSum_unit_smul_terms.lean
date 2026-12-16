-- Prove2me | Theorems.hex_bb.hex_d4.Thm_GlobalTheory_T_isClassSum_of_adicSum_unit_smul_terms
-- name    : GlobalTheory.T.isClassSum_of_adicSum_unit_smul_terms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:20:32.851626+00:00
-- url     : https://prove2.me/theorems/bbd4aea6-df6e-5d6e-b04a-582d969d556a
-- title:
--   T: is Class Sum of adic Sum unit smul terms
-- statement:
--   The T construction uses the is Class Sum of adic Sum unit smul terms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClassSumOfAdicSumUnitSmulTermsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClassSumOfAdicSumUnitSmulTermsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_65.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassSumOfAdicSumUnitSmulTerms
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_c3.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClassSumOfAdicSumUnitSmulTermsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Poinc GlobalTheory.UT
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isClassSum_of_adicSum_unit_smul_terms : ∀ (O : Type) [CommRing O] (bar : O → O) (q s : ℕ) (W : Matrix (Fin s) (Fin s) ℤ) (A : Type) [CommRing A] [IsLocalRing A] (Φ : VPre bar q W A) (y : Φ.Y) (N : ℕ), 1 ≤ N → ∀ (κ : Fin s → Φ.X y) (c : Φ.Q) (V' : Type) [CommRing V'] [IsLocalRing V'] (io : Φ.V y →+* V') (e : V'ˣ) (x : V'), SumI (maximalIdeal V') (fun nu : Fin s → Φ.X y => (e : V') * io (Φ.term y (κ + N • nu) c)) x → Φ.IsClassSum y N κ c io (((e⁻¹ : V'ˣ) : V') * x) := by sorry

-- Prove2me | Theorems.hex_b5.hex_34.Thm_GlobalTheory_T_integral_module_of_char_poly
-- name    : GlobalTheory.T.integral_module_of_char_poly
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T19:11:50.39238+00:00
-- url     : https://prove2.me/theorems/b534b390-43a9-561c-8289-e2b735f3930a
-- title:
--   T: integral module of char poly
-- statement:
--   The T construction uses the integral module of char poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModuleOfCharPolyStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralModuleOfCharPolyStatement.lean#L9-L10

import Mathlib
import Definitions.hex_10.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleOfCharPoly
import Mathlib
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_89.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralModuleOfCharPolyStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.integral_module_of_char_poly : ∀ (A : Type) [Ring A] [Algebra ℂ A] (Z : Subalgebra ℂ A) (I : Submodule ℂ A) (H : A), (∀ i ∈ I, H * i ∈ I) → ∀ (N : ℕ) (c q : ℕ → A), c N = 1 → (∀ k ≤ N, c k ∈ Z) → (∀ u : ℂ, ∑ k ∈ Finset.range (N + 1), u ^ k • c k - (u • (1 : A) + H) * ∑ k ∈ Finset.range N, u ^ k • q k ∈ I) → IsIntMod Z I H := by sorry

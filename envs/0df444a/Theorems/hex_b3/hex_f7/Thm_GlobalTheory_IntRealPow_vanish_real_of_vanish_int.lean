-- Prove2me | Theorems.hex_b3.hex_f7.Thm_GlobalTheory_IntRealPow_vanish_real_of_vanish_int
-- name    : GlobalTheory.IntRealPow.vanish_real_of_vanish_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:18:06.034925+00:00
-- url     : https://prove2.me/theorems/b3f74d9e-63c4-57e9-a35a-25c460e174ac
-- title:
--   Int Real Pow: vanish real of vanish int
-- statement:
--   The Int Real Pow construction uses the vanish real of vanish int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishRealOfVanishInt.lean#L32-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishRealOfVanishInt.lean#L32-L44

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_47.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreeMixedLinearRoot
import Definitions.hex_23.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishRealOfVanishInt
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.ArInt GlobalTheory.Mean4O
open scoped Classical
open GlobalTheory GlobalTheory.IntRealPow

theorem GlobalTheory.IntRealPow.vanish_real_of_vanish_int {ι : Type} [Fintype ι]
    (Φ : MvPolynomial (Option ι) ℝ →ₗ[ℝ] ℝ) (P : MvPolynomial (Option ι) ℝ) (e : ℕ)
    (h : ∀ n : ι → ℤ, Φ (P * rename some (lin fun i => (n i : ℝ)) ^ e) = 0) (β : ι → ℝ) :
    Φ (P * rename some (lin β) ^ e) = 0 := by sorry

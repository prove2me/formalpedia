-- Prove2me | Theorems.hex_71.hex_13.Thm_GlobalTheory_IntRealPow_exists_poly_eval
-- name    : GlobalTheory.IntRealPow.exists_poly_eval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:46:13.079485+00:00
-- url     : https://prove2.me/theorems/7113bdfd-2b3c-5fd5-a4d3-19345f31b9c2
-- title:
--   Int Real Pow: exists poly eval
-- statement:
--   The Int Real Pow construction uses the exists poly eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishRealOfVanishInt.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VanishRealOfVanishInt.lean#L10-L30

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

theorem GlobalTheory.IntRealPow.exists_poly_eval {ι : Type} [Fintype ι] (Φ : MvPolynomial (Option ι) ℝ →ₗ[ℝ] ℝ) (e : ℕ) :
    ∀ P : MvPolynomial (Option ι) ℝ, ∃ Q : MvPolynomial ι ℝ, ∀ β : ι → ℝ,
      Φ (P * rename some (lin β) ^ e) = eval β Q := by sorry

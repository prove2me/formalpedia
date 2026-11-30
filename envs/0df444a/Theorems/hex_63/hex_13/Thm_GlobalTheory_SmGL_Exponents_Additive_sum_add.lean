-- Prove2me | Theorems.hex_63.hex_13.Thm_GlobalTheory_SmGL_Exponents_Additive_sum_add
-- name    : GlobalTheory.SmGL.Exponents.Additive.sum_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T05:54:27.726751+00:00
-- url     : https://prove2.me/theorems/63130a8b-46f8-549b-8ddb-d57beb0a20dd
-- title:
--   Additive: sum add
-- statement:
--   The Additive construction uses the sum add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacquetWordMultiplicityAdditiveJordanHolder.lean#L70-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JacquetWordMultiplicityAdditiveJordanHolder.lean#L70-L79

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_cd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetModuleMapInjectiveOfInjectiveStatement
import Definitions.hex_47.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacquetWordMultiplicityAdditiveJordanHolder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents GlobalTheory.JHMult ValuativeRel
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.Exponents GlobalTheory.SmGL.Exponents.Additive
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {n : ℕ} {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]

theorem GlobalTheory.SmGL.Exponents.Additive.sum_add {I : Type 1} (f : I → ℕ∞) (x y : I →₀ ℤ) (hx : ∀ c, 0 ≤ x c) (hy : ∀ c, 0 ≤ y c) :
    ((x + y).sum fun c a => (a.toNat : ℕ∞) * f c) =
      (x.sum fun c a => (a.toNat : ℕ∞) * f c) + y.sum fun c a => (a.toNat : ℕ∞) * f c := by sorry

-- Prove2me | Theorems.hex_c7.hex_fc.Thm_GlobalTheory_ThFr_norm_pow_mul_prod_translConst
-- name    : GlobalTheory.ThFr.norm_pow_mul_prod_translConst
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:53:29.519789+00:00
-- url     : https://prove2.me/theorems/c7fc1653-e58f-535f-9852-aacbd9a866c7
-- title:
--   Th Fr: norm pow mul prod transl Const
-- statement:
--   The Th Fr construction uses the norm pow mul prod transl Const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/NormPowMulProdTranslConst.lean#L164-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/NormPowMulProdTranslConst.lean#L164-L169

import Mathlib
import Definitions.hex_16.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsProportionalOfSqLaw
import Definitions.hex_c8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_NormPowMulProdTranslConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex
open scoped ComplexConjugate Real
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (thetaChar omegaStd hermForm)
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open GlobalTheory.CanTh (canTh canMult translConst)
open GlobalTheory GlobalTheory.ThFr
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r} {g : ℕ}
  (idx : Fin g ≃ X.Ψ × Fin r)
variable {idx} {bas bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {q0 : ℕ} (hr : X.p0 + q0 = r) {n : ℕ}
variable (hs : IsSympl X bas) (hs' : IsSympl X bas') (hn : Even n)
include hs hs' hn
omit hs hs' hn

theorem GlobalTheory.ThFr.norm_pow_mul_prod_translConst {κ : ℂ} (hκ : ‖κ‖ = 1) (j : ℕ) (b b' : Fin g → ℝ)
    (s t s' t' : Fin n → Fin g → ℝ) :
    ‖κ ^ j * ∏ k, translConst b (s k) (t k) / translConst b' (s' k) (t' k)‖ = 1 := by sorry

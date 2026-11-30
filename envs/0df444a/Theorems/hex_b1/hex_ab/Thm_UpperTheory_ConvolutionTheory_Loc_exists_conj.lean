-- Prove2me | Theorems.hex_b1.hex_ab.Thm_UpperTheory_ConvolutionTheory_Loc_exists_conj
-- name    : UpperTheory.ConvolutionTheory.Loc.exists_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:35:18.068134+00:00
-- url     : https://prove2.me/theorems/b1ab5cbe-7a52-425f-90a9-2fe912979dc9
-- title:
--   Loc: exists conj
-- statement:
--   The Loc construction uses the exists conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ContractRow.lean#L224-L272
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ContractRow.lean#L224-L272

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_a0.hex_c8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ContractRow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix UpperTheory.ConvolutionTheory.Loc
open UpperTheory UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.Loc
variable {E : Type} [Field E] [ValuativeRel E]
variable [TopologicalSpace E] [IsNonarchimedeanLocalField E]
open GlobalTheory.PRep GlobalTheory.SmGL

theorem UpperTheory.ConvolutionTheory.Loc.exists_conj {n : ℕ} {σ : E ≃+* E} (hσ : Isom σ) (t : Fin n → Eˣ) {r ρ : ValueGroupWithZero E} (hr : r ≤ ρ)
    (hρ : ρ < 1) (ht : ∀ j l, j < l → valuation E ((t j : E) / t l) ≤ ρ) (b : GL (Fin n) E)
    (hb1 : ∀ j l, valuation E (b.val j l) ≤ 1) (hc1 : ∀ j l, valuation E (b⁻¹.val j l) ≤ 1)
    (hbd : ∀ j, valuation E (b.val j j) = 1) (hcd : ∀ j, valuation E (b⁻¹.val j j) = 1)
    (hbl : ∀ j l, l < j → valuation E (b.val j l) ≤ r)
    (hcu : ∀ j l, j < l → valuation E ((t j : E) / t l * b⁻¹.val j l) ≤ r) :
    ∃ k ∈ ball n r, (∀ i j, valuation E (k⁻¹.val i j) ≤ 1) ∧ ∃ s : Fin n → Eˣ,
      (∀ i, valuation E ((((s i)⁻¹ : Eˣ) : E) - b⁻¹.val i i) ≤ r) ∧
      diagT E (Fin n) t * b = k⁻¹ * diagT E (Fin n) (t * s) * sg σ k := by sorry

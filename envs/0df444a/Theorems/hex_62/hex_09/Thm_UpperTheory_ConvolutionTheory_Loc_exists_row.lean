-- Prove2me | Theorems.hex_62.hex_09.Thm_UpperTheory_ConvolutionTheory_Loc_exists_row
-- name    : UpperTheory.ConvolutionTheory.Loc.exists_row
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:23:00.260577+00:00
-- url     : https://prove2.me/theorems/62093b59-add4-5567-8352-8dd5e348af07
-- title:
--   Loc: exists row
-- statement:
--   The Loc construction uses the exists row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ContractRow.lean#L134-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ContractRow.lean#L134-L220

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_a0.hex_c8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ContractRow
import Theorems.hex_5c.hex_bb.Thm_Formalism_LogVandermondeBounds_StandardLattice_exists_row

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

theorem UpperTheory.ConvolutionTheory.Loc.exists_row {n : ℕ} {σ : E ≃+* E} (hσ : Isom σ) (t : Fin n → Eˣ) {r ρ : ValueGroupWithZero E} (hr : r ≤ ρ)
    (hρ : ρ < 1) (ht : ∀ j l, j < l → valuation E ((t j : E) / t l) ≤ ρ) (b c : Matrix (Fin n) (Fin n) E)
    (hcb : c * b = 1) (hb1 : ∀ j l, valuation E (b j l) ≤ 1) (hc1 : ∀ j l, valuation E (c j l) ≤ 1)
    (hbd : ∀ j, valuation E (b j j) = 1) (hcd : ∀ j, valuation E (c j j) = 1)
    (hbl : ∀ j l, l < j → valuation E (b j l) ≤ r)
    (hcu : ∀ j l, j < l → valuation E ((t j : E) / t l * c j l) ≤ r) (i : Fin n) :
    ∃ (x : Fin n → E) (μ : E), valuation E (μ - c i i) ≤ r ∧
      (∀ l, valuation E (x l - (1 : Matrix (Fin n) (Fin n) E) i l) ≤ r) ∧
      ∀ j, x j * t j * μ = t i * ∑ l, σ (x l) * c l j := by sorry

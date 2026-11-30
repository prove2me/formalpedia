-- Prove2me | Theorems.hex_c4.hex_a0.Thm_UpperTheory_ConvolutionTheory_Loc_exists_fixed
-- name    : UpperTheory.ConvolutionTheory.Loc.exists_fixed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:23:00.19405+00:00
-- url     : https://prove2.me/theorems/c4a01e35-12d7-5953-abb3-4679315e9ece
-- title:
--   Loc: exists fixed
-- statement:
--   The Loc construction uses the exists fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ContractRow.lean#L83-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ContractRow.lean#L83-L132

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

theorem UpperTheory.ConvolutionTheory.Loc.exists_fixed {n : ℕ} (e : Fin n → E) (r ρ : ValueGroupWithZero E) (hρ : ρ < 1)
    (F : (Fin n → E) → (Fin n → E))
    (hF : ∀ x, (∀ l, valuation E (x l - e l) ≤ r) → ∀ l, valuation E (F x l - e l) ≤ r)
    (hc : ∀ x y γ, (∀ l, valuation E (x l - e l) ≤ r) → (∀ l, valuation E (y l - e l) ≤ r) →
      (∀ l, valuation E (x l - y l) ≤ γ) → ∀ l, valuation E (F x l - F y l) ≤ ρ * γ) :
    ∃ x, (∀ l, valuation E (x l - e l) ≤ r) ∧ F x = x := by sorry

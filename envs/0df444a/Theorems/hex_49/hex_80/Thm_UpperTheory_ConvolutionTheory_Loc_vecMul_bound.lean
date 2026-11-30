-- Prove2me | Theorems.hex_49.hex_80.Thm_UpperTheory_ConvolutionTheory_Loc_vecMul_bound
-- name    : UpperTheory.ConvolutionTheory.Loc.vecMul_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:21:38.824135+00:00
-- url     : https://prove2.me/theorems/4980f914-2174-5702-bf28-d9d012e1b878
-- title:
--   Loc: vec Mul bound
-- statement:
--   The Loc construction uses the vec Mul bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ContractRow.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ContractRow.lean#L9-L37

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

theorem UpperTheory.ConvolutionTheory.Loc.vecMul_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) E) (h1 : ∀ j l, valuation E (M j l) ≤ 1)
    (hd : ∀ j, valuation E (M j j) = 1) (hl : ∀ j l, l < j → valuation E (M j l) < 1) (i : ℕ) (e : Fin n → E)
    (γ : ValueGroupWithZero E) (h0 : ∀ l : Fin n, i ≤ l → e l = 0)
    (hb : ∀ j : Fin n, (j : ℕ) < i → valuation E (∑ l, e l * M l j) ≤ γ) (l₀ : Fin n) : valuation E (e l₀) ≤ γ := by sorry

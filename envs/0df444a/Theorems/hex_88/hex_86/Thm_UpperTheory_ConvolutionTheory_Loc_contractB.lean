-- Prove2me | Theorems.hex_88.hex_86.Thm_UpperTheory_ConvolutionTheory_Loc_contractB
-- name    : UpperTheory.ConvolutionTheory.Loc.contractB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:23:23.247164+00:00
-- url     : https://prove2.me/theorems/88868fe2-8585-582c-bdba-cb6ef2f699fb
-- title:
--   Loc: contract B
-- statement:
--   The Loc construction uses the contract B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ContractB.lean#L257-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/ContractB.lean#L257-L282

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_32.hex_31.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ContractB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc

theorem UpperTheory.ConvolutionTheory.Loc.contractB :
    ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (σ : E ≃+* E), Isom σ → ∀ t : Fin n → Eˣ, Strict t → ∀ r : ValueGroupWithZero E, r < 1 →
      ∀ a ∈ ball n r, ∀ b ∈ ball n r, ∃ k ∈ ball n r, ∃ s : Fin n → Eˣ, (∀ i, valuation E ((s i : E) - 1) ≤ r) ∧
        a * diagT E (Fin n) t * b = k⁻¹ * diagT E (Fin n) (t * s) * sg σ k := by sorry

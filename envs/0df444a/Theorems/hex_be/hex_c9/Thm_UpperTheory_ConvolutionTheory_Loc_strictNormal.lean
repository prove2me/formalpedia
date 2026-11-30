-- Prove2me | Theorems.hex_be.hex_c9.Thm_UpperTheory_ConvolutionTheory_Loc_strictNormal
-- name    : UpperTheory.ConvolutionTheory.Loc.strictNormal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:29:45.031897+00:00
-- url     : https://prove2.me/theorems/bec955fd-e2e6-57fb-8666-d3f295b0bdea
-- title:
--   Loc: strict Normal
-- statement:
--   The Loc construction uses the strict Normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/StrictNormal.lean#L5-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/StrictNormal.lean#L5-L55

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
import Definitions.hex_63.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_StrictNormal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc

theorem UpperTheory.ConvolutionTheory.Loc.strictNormal :
    ∀ (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] (n : ℕ) (σ : E ≃+* E) (q : ℕ), Cyc σ q → ∀ t t' : Fin n → Eˣ, Strict t → Strict t' → ∀ x : GL (Fin n) E,
      x⁻¹ * diagT E (Fin n) t * sg σ x = diagT E (Fin n) t' → ∃ s : Fin n → Eˣ, x = diagT E (Fin n) s := by sorry

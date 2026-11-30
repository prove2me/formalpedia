-- Prove2me | Theorems.hex_b6.hex_64.Thm_HostParam_SlopeTestRemainingChoices_GaussRoot_exists_gauss
-- name    : HostParam.SlopeTestRemainingChoices.GaussRoot.exists_gauss
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:54:01.085488+00:00
-- url     : https://prove2.me/theorems/b664215e-673f-53c2-96fb-adac77e84b08
-- title:
--   Gauss Root: exists gauss
-- statement:
--   The Gauss Root construction uses the exists gauss property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/QuadraticCharacters/GaussRoot.lean#L10-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/QuadraticCharacters/GaussRoot.lean#L10-L49

import Definitions.hex_96.hex_ed.Def_Development_AutomorphicArithmetic_QuadraticCharacters_FieldOf
import Definitions.hex_6d.hex_d6.Def_Development_AutomorphicArithmetic_QuadraticCharacters_A0InfStabilizerTrivial
import Definitions.hex_e2.hex_5b.Def_Development_AutomorphicArithmetic_QuadraticCharacters_GaussRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IntermediateField
open HostParam
open HostParam.SlopeTestRemainingChoices HostParam.SlopeTestRemainingChoices.GaussRoot

theorem HostParam.SlopeTestRemainingChoices.GaussRoot.exists_gauss {K : Type} [Field K] [CharZero K] {d : ℕ} [hd : Fact d.Prime]
    (hd4 : d % 4 = 3) {ζ : K} (hζ : IsPrimitiveRoot ζ d) :
    ∃ G : K, G ^ 2 = -(d : K) ∧ ∀ (σ : K →+* K) (a : ℕ), a.Coprime d → σ ζ = ζ ^ a →
      σ G = ((quadraticChar (ZMod d) (a : ZMod d) : ℤ) : K) * G := by sorry

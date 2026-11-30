-- Prove2me | Theorems.hex_cd.hex_9f.Thm_Formalism_BasicNotions_dvd_norm_sub_one
-- name    : Formalism.BasicNotions.dvd_norm_sub_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T16:23:59.463223+00:00
-- url     : https://prove2.me/theorems/cd9f39b3-341e-5276-be04-898a96899015
-- title:
--   Basic Notions: dvd norm sub one
-- statement:
--   The Basic Notions construction uses the dvd norm sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/IntCastDvdOfDvdIntegers.lean#L19-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/IntCastDvdOfDvdIntegers.lean#L19-L41

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField

theorem Formalism.BasicNotions.dvd_norm_sub_one (E : Type) [Field E] [NumberField E] (σ : E ≃ₐ[ℚ] E) (π : 𝓞 E) (T M : ℕ)
    (hT : (π : E) * σ (π : E) = (T : E)) (hπ : (π - 1) ∈ Ideal.span {((M : ℕ) : 𝓞 E)}) :
    (M : ℤ) ∣ (T : ℤ) - 1 := by sorry

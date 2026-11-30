-- Prove2me | Theorems.hex_cd.hex_37.Thm_GlobalTheory_valuation_of_generator_of_pow
-- name    : GlobalTheory.valuation_of_generator_of_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:12:18.670831+00:00
-- url     : https://prove2.me/theorems/cd37492f-8a93-4df0-bd92-0fb6d2e40bf8
-- title:
--   Global Theory: valuation of generator of pow
-- statement:
--   The Global Theory construction uses the valuation of generator of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuationOfGeneratorOfPow.lean#L6-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ValuationOfGeneratorOfPow.lean#L6-L16

import Mathlib
import Definitions.hex_4e.hex_38.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationOfGeneratorOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory

theorem GlobalTheory.valuation_of_generator_of_pow (K : Type) [Field K] [NumberField K]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (n : ℕ) (π : 𝓞 K) (h : 𝔭.asIdeal ^ n = Ideal.span {π}) :
    𝔭.valuation K (π : K) = WithZero.exp (-(n : ℤ)) := by sorry

-- Prove2me | Theorems.hex_6f.hex_6a.Thm_GlobalTheory_T_quadratic_norm_hecke_char_ramified_below_ramified_prime
-- name    : GlobalTheory.T.quadratic_norm_hecke_char_ramified_below_ramified_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:07:10.873669+00:00
-- url     : https://prove2.me/theorems/6f6a3982-ed9a-5b41-88e4-f62db24ddcf4
-- title:
--   T: quadratic norm hecke char ramified below ramified prime
-- statement:
--   The T construction uses the quadratic norm hecke char ramified below ramified prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/QuadraticNormHeckeCharRamifiedBelowRamifiedPrimeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/QuadraticNormHeckeCharRamifiedBelowRamifiedPrimeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_09.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticNormHeckeCharRamifiedBelowRamifiedPrime
import Mathlib
import Definitions.hex_35.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadraticNormHeckeCharRamifiedBelowRamifiedPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host UpperTheory.V.Published
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quadratic_norm_hecke_char_ramified_below_ramified_prime : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M], Module.finrank K M = 2 → ∀ η : HChar K, IsNormChar M η → ∀ w : HeightOneSpectrum (𝓞 M), ¬ Algebra.IsUnramifiedAt (𝓞 K) w.asIdeal → ¬ η.UnrAt (w.under (𝓞 K)) := by sorry

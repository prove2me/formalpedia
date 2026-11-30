-- Prove2me | Theorems.hex_84.hex_c9.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_dvd_coeffs_of_mem_span_distinguished
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.dvd_coeffs_of_mem_span_distinguished
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:37:35.777356+00:00
-- url     : https://prove2.me/theorems/84c93145-24c8-4796-b828-18a6d4ac91f6
-- title:
--   Frobenius Power Series: dvd coeffs of mem span distinguished
-- statement:
--   The Frobenius Power Series construction uses the dvd coeffs of mem span distinguished property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean#L77-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean#L77-L139

import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.dvd_coeffs_of_mem_span_distinguished {ϖ : O} (hϖ : Irreducible ϖ) {Xg : O⟦X⟧} (hX : IsDist Xg) (hD : 1 ≤ wdeg Xg)
    (S : Finset ℕ) (y : ℕ) (hS : ∀ i ∈ S, i < y) (u : ℕ → O⟦X⟧) (hu : ∀ i ∈ S, IsUnit (u i))
    (c : ℕ → O) (h : (∑ i ∈ S, u i * C (c i) * Xg ^ i) ∈ Ideal.span {Xg ^ y, C ϖ}) :
    ∀ i ∈ S, ϖ ∣ c i := by sorry

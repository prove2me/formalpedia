-- Prove2me | Theorems.hex_72.hex_a7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Mprime
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.Mprime
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:37:14.8998+00:00
-- url     : https://prove2.me/theorems/72a7d080-c748-5f08-82a3-893c47dc507d
-- title:
--   Frobenius Power Series: Mprime
-- statement:
--   The Frobenius Power Series construction uses the Mprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean#L189-L236
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/DvdCoeffsOfMemSpanDistinguished.lean#L189-L236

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
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.Mprime {Xg : O⟦X⟧} (hX : IsDist Xg) (hD : 1 ≤ wdeg Xg) (I : Finset ℕ)
    (u : ℕ → O⟦X⟧) (hu : ∀ i ∈ I, IsUnit (u i)) (c : ℕ → O) (hc : ∀ i ∈ I, c i ≠ 0) (y k : ℕ) :
    (∑ i ∈ I, u i * C (c i) * Xg ^ i) ∈ Ideal.span {Xg ^ y, C ϖ ^ k} ↔
      ∀ i ∈ I, i < y → (k : ℕ∞) ≤ IsDiscreteValuationRing.addVal O (c i) := by sorry

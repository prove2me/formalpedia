-- Prove2me | Theorems.hex_8c.hex_df.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_lemmaG_lagr
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.lemmaG_lagr
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:27:11.125913+00:00
-- url     : https://prove2.me/theorems/8cdf88e7-8f18-43b7-8824-1509e0545e27
-- title:
--   Frobenius Power Series: lemma G lagr
-- statement:
--   The Frobenius Power Series construction uses the lemma G lagr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SmulEqZeroOfAevalProd.lean#L356-L418
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SmulEqZeroOfAevalProd.lean#L356-L418

import Mathlib
import Definitions.hex_95.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SmulEqZeroOfAevalProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Polynomial

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.lemmaG_lagr (l : ℕ) [Fact l.Prime] {O : Type*} [CommRing O] [IsDomain O]
    {V : Type*} [AddCommGroup V] [Module O V] (T : Module.End O V) (c : ℤ → O) (hl0 : (l : O) ≠ 0)
    (hc : ∀ j j' : ℤ, j ≠ j' → Associated (c j - c j') ((l : O) ^ padicValInt l (j - j')))
    (a S η b E : ℕ) (ha : 1 ≤ a) (hb : 2 * a + η + 1 ≤ b) (S₂ : Finset ℤ)
    (hS₂ : S₂ ⊆ Finset.Icc ((b : ℤ) + 1) ((b : ℤ) + S + a) ∪ Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + a))
    (x : V)
    (h₁ : aeval T (∏ j ∈ Finset.range a, (X - C (c ((b : ℤ) - j)))) x = 0)
    (h₂ : aeval T (∏ m ∈ S₂, (X - C (c m))) x = 0)
    (hE : ⌊((3 * a + S + 2 * η : ℕ) - 2 : ℝ) / ((l : ℝ) - 1) + Real.logb l ((b : ℝ) + η - 1)⌋₊ ≤ E) :
    ((l : O) ^ E) • x = 0 := by sorry

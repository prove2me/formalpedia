-- Prove2me | Theorems.hex_c6.hex_97.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_lemmaG_exp
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.lemmaG_exp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:22:24.957357+00:00
-- url     : https://prove2.me/theorems/c697d0f5-a8c4-4faa-9cbb-a57bece48d8b
-- title:
--   Frobenius Power Series: lemma G exp
-- statement:
--   The Frobenius Power Series construction uses the lemma G exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SmulEqZeroOfAevalProd.lean#L240-L354
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/SmulEqZeroOfAevalProd.lean#L240-L354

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.lemmaG_exp (l : ℕ) [Fact l.Prime] (a S η b : ℕ) (ha : 1 ≤ a) (hb : 2 * a + η + 1 ≤ b)
    (S₂ : Finset ℤ)
    (hS₂ : S₂ ⊆ Finset.Icc ((b : ℤ) + 1) ((b : ℤ) + S + a) ∪ Finset.Icc (1 - (η : ℤ)) ((η : ℤ) + a))
    (m : ℤ) (hm : m ∈ Finset.Icc ((b : ℤ) - a + 1) b) :
    (((∑ m' ∈ (Finset.Icc ((b : ℤ) - a + 1) b).erase m, padicValInt l (m - m')) +
        ∑ m' ∈ S₂, padicValInt l (m - m') : ℕ) : ℝ) ≤
      ((3 * a + S + 2 * η : ℕ) - 2 : ℝ) / ((l : ℝ) - 1) + Real.logb l ((b : ℝ) + η - 1) := by sorry

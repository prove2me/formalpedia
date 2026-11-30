-- Prove2me | Theorems.hex_a1.hex_d6.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_content_bound_level_ideal
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.content_bound_level_ideal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:27:01.445796+00:00
-- url     : https://prove2.me/theorems/a1d6d1a5-cf98-4089-bb61-3e7012e3fa7e
-- title:
--   Frobenius Power Series: content bound level ideal
-- statement:
--   The Frobenius Power Series construction uses the content bound level ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ContentBoundLevelIdeal.lean#L39-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/ContentBoundLevelIdeal.lean#L39-L84

import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Definitions.hex_b4.hex_dd.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ContentBoundLevelIdeal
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
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {l : ℕ} [Fact l.Prime] (P : PhiData O l)

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.content_bound_level_ideal {ϖ : O} (hϖ : Irreducible ϖ) (w b₀ B s₁ : ℕ) (hw : 1 ≤ w) (hs₁ : 1 ≤ s₁)
    (hB : (b₀ + l - 1) / l + s₁ ≤ B)
    (h : P.p 2 ^ w * X ^ b₀ ∈ Ideal.span {C ϖ ^ (eO (O := O) l * s₁), P.p 1 ^ B}) :
    (s₁ : ℝ) ≤ max 0 ((w : ℝ) - ((B - ((b₀ + l - 1) / l + s₁ - 1) : ℕ) : ℝ) / l + 2 +
      Real.logb l w) := by sorry

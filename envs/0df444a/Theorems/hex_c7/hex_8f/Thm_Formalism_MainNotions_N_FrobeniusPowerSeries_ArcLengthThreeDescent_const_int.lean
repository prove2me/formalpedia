-- Prove2me | Theorems.hex_c7.hex_8f.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeDescent_const_int
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeDescent.const_int
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:28:10.16712+00:00
-- url     : https://prove2.me/theorems/c78f3df3-dc31-5625-8204-211755f47ec9
-- title:
--   Arc Length Three Descent: const int
-- statement:
--   The Arc Length Three Descent construction uses the const int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsDistPow.lean#L63-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsDistPow.lean#L63-L106

import Definitions.hex_63.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsPhiBridge
import Definitions.hex_f8.hex_c0.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SaturationFractionModule
import Definitions.hex_b8.hex_8a.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_IsDistPow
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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeDescent.const_int {ϖ : O} (hϖ : Irreducible ϖ) (b₁ y κ K : ℕ) (x : O) (α β : O⟦X⟧)
    (h : C ((l : O) ^ κ) * α - C x * P.p 1 ^ b₁ = P.p 2 ^ y * β)
    (hK : cont ϖ (P.p 1 ^ y) ((X : O⟦X⟧) ^ b₁) ≤ ((eO (O := O) l * K : ℕ) : ℕ∞)) :
    ∃ X₂ : O, (l : O) ^ κ * X₂ = (l : O) ^ K * x := by sorry

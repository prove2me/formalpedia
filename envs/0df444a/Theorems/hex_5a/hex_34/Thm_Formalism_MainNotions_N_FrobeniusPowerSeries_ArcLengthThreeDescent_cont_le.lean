-- Prove2me | Theorems.hex_5a.hex_34.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ArcLengthThreeDescent_cont_le
-- name    : Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeDescent.cont_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T23:28:13.776456+00:00
-- url     : https://prove2.me/theorems/5a340a50-e8fc-5132-9614-ebd7b14267ad
-- title:
--   Arc Length Three Descent: cont le
-- statement:
--   The Arc Length Three Descent construction uses the cont le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsDistPow.lean#L108-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/RepresentationCongruences/IsDistPow.lean#L108-L127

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

theorem Formalism.MainNotions.N.FrobeniusPowerSeries.ArcLengthThreeDescent.cont_le {ϖ : O} (hϖ : Irreducible ϖ) (b₁ y : ℕ) (hy : 1 ≤ y) (hge : l * y ≤ b₁) :
    cont ϖ (P.p 1 ^ y) ((X : O⟦X⟧) ^ b₁) ≤
      ((eO (O := O) l * ((b₁ + l - 1) / l - (y - 1) +
        padicValNat l (((b₁ + l - 1) / l).choose (y - 1))) : ℕ) : ℕ∞) := by sorry

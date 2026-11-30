-- Prove2me | Theorems.hex_a5.hex_c3.Thm_Formalism_MainNotions_TwOe_vK_eq_of_frac
-- name    : Formalism.MainNotions.TwOe.vK_eq_of_frac
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:33:24.618518+00:00
-- url     : https://prove2.me/theorems/a5c32f10-66d3-5138-8f15-b4b997f78834
-- title:
--   Tw Oe: v K eq of frac
-- statement:
--   The Tw Oe construction uses the v K eq of frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/VKEqOfFrac.lean#L62-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/VKEqOfFrac.lean#L62-L91

import Definitions.hex_22.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CommutingEndomorphismPreservesInvariants
import Definitions.hex_3c.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_VKEqOfFrac
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwOe
open Formalism.MainNotions.BlochKatoReduction.Gen
variable {R R' : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing R'] [IsDomain R'] [IsDiscreteValuationRing R'] [Algebra R R']

theorem Formalism.MainNotions.TwOe.vK_eq_of_frac (l : ℕ) {x : FractionRing R} (hx : x ≠ 0) {a b : R} (hb : b ≠ 0)
    (h : x * algebraMap R (FractionRing R) b = algebraMap R (FractionRing R) a) :
    vK R l x = nval R l a - nval R l b := by sorry

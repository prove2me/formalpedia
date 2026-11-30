-- Prove2me | Theorems.hex_c7.hex_69.Thm_Formalism_MainNotions_TwOe_vK_map
-- name    : Formalism.MainNotions.TwOe.vK_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:45:04.828636+00:00
-- url     : https://prove2.me/theorems/c769b544-ce11-5133-aa1e-bc6d47d2e117
-- title:
--   Tw Oe: v K map
-- statement:
--   The Tw Oe construction uses the v K map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/VKEqOfFrac.lean#L96-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/VKEqOfFrac.lean#L96-L113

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

theorem Formalism.MainNotions.TwOe.vK_map (hinj : Function.Injective (algebraMap R R')) [Module.Finite R R'] (l : ℕ) {x : FractionRing R}
    (hx : x ≠ 0) : vK R' l (fracMap hinj x) = vK R l x := by sorry

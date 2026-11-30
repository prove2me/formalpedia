-- Prove2me | Theorems.hex_84.hex_5b.Thm_Formalism_MainNotions_LemmaBAlt_lift_substitution_letter
-- name    : Formalism.MainNotions.LemmaBAlt.lift_substitution_letter
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:27:41.494819+00:00
-- url     : https://prove2.me/theorems/845b0dd2-8f30-518a-9676-24e528433fc5
-- title:
--   Lemma BAlt: lift substitution letter
-- statement:
--   The Lemma BAlt construction uses the lift substitution letter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnOrder.lean#L103-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnOrder.lean#L103-L129

import Definitions.hex_14.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_SelfDualLatticesOneOrbit
import Definitions.hex_e2.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnOrder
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
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable (p f : ℕ) [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra (WF p f) O] {N r K : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.lift_substitution_letter (w : O) (LL : LiftLetters (Fin N)) (g g' : Matrix (Fin (r + K)) (Fin (r + K)) (WF p f))
    (hg : IsGLW g) (hg' : IsGLW g') (i : Fin N) (b : Fin (r + K)) :
    liftSubst p f O w r LL g' (letG p f (O := O) LL g i b) =
      MvPolynomial.map (algebraMap O (KK O)) (zetaL p f w LL g g' i b) := by sorry

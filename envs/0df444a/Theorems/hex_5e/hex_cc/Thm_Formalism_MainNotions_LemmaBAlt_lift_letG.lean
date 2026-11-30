-- Prove2me | Theorems.hex_5e.hex_cc.Thm_Formalism_MainNotions_LemmaBAlt_lift_letG
-- name    : Formalism.MainNotions.LemmaBAlt.lift_letG
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:15:49.598622+00:00
-- url     : https://prove2.me/theorems/5eccb006-1756-5e42-928d-a8a002fe8829
-- title:
--   Lemma BAlt: lift let G
-- statement:
--   The Lemma BAlt construction uses the lift let G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnCongruence.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftedColumnCongruence.lean#L14-L35

import Definitions.hex_a6.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColStepFactor
import Definitions.hex_2d.hex_5b.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnCongruence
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

theorem Formalism.MainNotions.LemmaBAlt.lift_letG (w : O) (LL : LiftLetters (Fin N)) (g : Matrix (Fin (r + K)) (Fin (r + K)) (WF p f)) (hg : IsGLW g)
    (i : Fin N) (b : Fin (r + K)) :
    liftSubst p f O w r LL g (letG p f (O := O) LL g i b) =
      MvPolynomial.map (algebraMap O (KK O)) (yO w LL i b) := by sorry

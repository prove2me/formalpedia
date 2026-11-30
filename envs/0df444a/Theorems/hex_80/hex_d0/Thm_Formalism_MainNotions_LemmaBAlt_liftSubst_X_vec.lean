-- Prove2me | Theorems.hex_80.hex_d0.Thm_Formalism_MainNotions_LemmaBAlt_liftSubst_X_vec
-- name    : Formalism.MainNotions.LemmaBAlt.liftSubst_X_vec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T07:12:07.003224+00:00
-- url     : https://prove2.me/theorems/80d0f284-2bb3-4150-9b7f-ec6c5b0dde8c
-- title:
--   Lemma BAlt: lift Subst X vec
-- statement:
--   The Lemma BAlt construction uses the lift Subst X vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L296-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L296-L312

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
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
variable (p f : ℕ) [Fact p.Prime] {k : ℕ}
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra (WF p f) O]

theorem Formalism.MainNotions.LemmaBAlt.liftSubst_X_vec {ι : Type} (w : O) (LL : LiftLetters ι) (r : ℕ) (g : Matrix (Fin k) (Fin k) (WF p f))
    (hg : IsGLW g) (l : ι) (a : Fin k) (hv : LL.vec l = true) :
    liftSubst p f O w r LL g (X (l, a)) =
      ∑ b : Fin k, C (algebraMap O (KK O) (dW O w LL r l b)) * X (l, b) * C (sigMat p f O g⁻¹ (LL.pos l) b a) := by sorry

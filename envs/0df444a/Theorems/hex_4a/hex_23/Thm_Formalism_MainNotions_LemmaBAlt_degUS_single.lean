-- Prove2me | Theorems.hex_4a.hex_23.Thm_Formalism_MainNotions_LemmaBAlt_degUS_single
-- name    : Formalism.MainNotions.LemmaBAlt.degUS_single
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:51:25.775339+00:00
-- url     : https://prove2.me/theorems/4a235bbd-ed8e-5e3f-ae46-b68652685b2c
-- title:
--   Lemma BAlt: deg US single
-- statement:
--   The Lemma BAlt construction uses the deg US single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L137-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/LiftSubstitutionCoeffDivisible.lean#L137-L141

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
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
variable (p f : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsDomain O] [Algebra (WF p f) O] {k : ℕ}

theorem Formalism.MainNotions.LemmaBAlt.degUS_single {ι : Type} (LL : LiftLetters ι) (r : ℕ) (v : ι × Fin k) :
    degUS LL r (Finsupp.single v 1) =
      if (LL.vec v.1 = true ∧ r ≤ v.2.val) ∨ (LL.vec v.1 = false ∧ v.2.val < r) then 1 else 0 := by sorry

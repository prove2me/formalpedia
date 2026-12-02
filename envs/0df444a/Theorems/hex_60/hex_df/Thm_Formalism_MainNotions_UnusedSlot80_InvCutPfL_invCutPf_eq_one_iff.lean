-- Prove2me | Theorems.hex_60.hex_df.Thm_Formalism_MainNotions_UnusedSlot80_InvCutPfL_invCutPf_eq_one_iff
-- name    : Formalism.MainNotions.UnusedSlot80.InvCutPfL.invCutPf_eq_one_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:43:46.096166+00:00
-- url     : https://prove2.me/theorems/60df6a4a-10c2-58cb-af99-fe809497a2b5
-- title:
--   Inv Cut Pf L: inv Cut Pf eq one iff
-- statement:
--   The Inv Cut Pf L construction uses the inv Cut Pf eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ReductionZeroOfPrincipalUnit.lean#L75-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ReductionZeroOfPrincipalUnit.lean#L75-L77

import Mathlib
import Definitions.hex_ce.hex_a3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvLevCoreOfParts
import Definitions.hex_c8.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsUnitOfMk
import Definitions.hex_4c.hex_cd.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_LevBasicsD
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_4f.hex_b6.Def_Formalism_SharpRestriction_LevelLetterCocycles_IsobaricMultiplicityOne
import Definitions.hex_4c.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_ReductionZeroOfPrincipalUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.InvCutPfL
open Formalism.MainNotions.N.Ln03 Formalism.MainNotions.UnusedSlot80.InvCut
variable {l : ℕ} [Fact l.Prime]

theorem Formalism.MainNotions.UnusedSlot80.InvCutPfL.invCutPf_eq_one_iff {k : ℕ} {z : ℤ_[l]} :
    PadicInt.toZModPow k z = 1 ↔ z - 1 ∈ Ideal.span {(l : ℤ_[l]) ^ k} := by sorry

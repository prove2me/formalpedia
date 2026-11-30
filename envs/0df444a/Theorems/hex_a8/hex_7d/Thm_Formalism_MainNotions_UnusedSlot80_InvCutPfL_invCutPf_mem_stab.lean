-- Prove2me | Theorems.hex_a8.hex_7d.Thm_Formalism_MainNotions_UnusedSlot80_InvCutPfL_invCutPf_mem_stab
-- name    : Formalism.MainNotions.UnusedSlot80.InvCutPfL.invCutPf_mem_stab
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:25:32.219903+00:00
-- url     : https://prove2.me/theorems/a87d8e2d-b38f-5403-bae8-3bacb089e67a
-- title:
--   Inv Cut Pf L: inv Cut Pf mem stab
-- statement:
--   The Inv Cut Pf L construction uses the inv Cut Pf mem stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ReductionZeroOfPrincipalUnit.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/ReductionZeroOfPrincipalUnit.lean#L38-L39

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
variable (LL : Type) [Field LL] (l : ℕ) [Fact l.Prime] (s : ℕ)

theorem Formalism.MainNotions.UnusedSlot80.InvCutPfL.invCutPf_mem_stab (f : Rs LL l s → LL) (a : (ZMod (l ^ (s + 1)))ˣ) :
    a ∈ invCutPf_stab LL l s f ↔ precomp LL l s a f = f := by sorry

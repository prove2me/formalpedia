-- Prove2me | Theorems.hex_c8.hex_4f.Thm_GlobalTheory_IrrSubImage_isSubquotient_subQuot
-- name    : GlobalTheory.IrrSubImage.isSubquotient_subQuot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:40:15.346507+00:00
-- url     : https://prove2.me/theorems/c84f03bf-ccc3-44ab-9ff5-189bd0683d56
-- title:
--   Irr Sub Image: is Subquotient sub Quot
-- statement:
--   The Irr Sub Image construction uses the is Subquotient sub Quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientSemisimpleRestriction.lean#L194-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubquotientSemisimpleRestriction.lean#L194-L196

import Mathlib
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_03.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientSemisimpleRestriction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.IrrSubImage
variable {k H V Y Q : Type} [Field k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup Y]
  [Module k Y] [AddCommGroup Q] [Module k Q]
variable {G X : Type} [Group G] [AddCommGroup X] [Module k X]

theorem GlobalTheory.IrrSubImage.isSubquotient_subQuot {σ : Representation k G X} (M M' : Subrepresentation σ) :
    IsSubquotient (subQuot M M') σ := by sorry
